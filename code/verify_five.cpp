// Verify the two inequalities in the paper directly, with integer arithmetic.
// This file has no inputs besides the binary certificate. The search
// algorithm and its short-pattern table are not used for verification.
#include <algorithm>
#include <array>
#include <cstdint>
#include <fstream>
#include <iostream>
#include <map>
#include <set>
#include <stdexcept>
#include <string>
#include <vector>
using namespace std;

using Num = uint64_t;
using Cell = uint32_t;
using Ren = array<int,5>;
constexpr int cap=12;

void require(bool yes, const string &why) {
    if (!yes) throw runtime_error(why);
}

string rename_word(string w, Ren *out=nullptr) {
    Ren image;
    image.fill(-1);
    int next=0;
    for (char &letter : w) {
        int &slot=image[letter-'0'];
        if (slot<0) slot=next++;
        letter=char('0'+slot);
    }
    for (int &slot : image) if (slot<0) slot=next++;
    if (out) *out=image;
    return w;
}

struct Move { int target=-1; Ren p{}; };
vector<array<Move,5>> T;

// All partitions into two equal-sized subsequences, whether primitive or
// not. Enumerate all root words up to renaming. Delete any resulting
// square containing a shorter one. The resulting set is prefix-free.
void build_dfa() {
    set<string> bad;
    int power=1;
    for (int k=1; k<=6; ++k) {
        set<string> squares;
        power*=5;
        for (int n=0; n<power; ++n) {
            int t=n;
            string root;
            for (int j=0; j<k; ++j,t/=5) root+=char('0'+t%5);
            if (rename_word(root)!=root) continue;
            string mask(k,'0');
            mask+=string(k,'1');
            do {
                int index[2]={0,0};
                string w;
                for (char c : mask) w+=root[index[c-'0']++];
                squares.insert(rename_word(w));
            } while (next_permutation(mask.begin(),mask.end()));
        }
        for (auto &w : squares) {
            bool minimal=true;
            for (int len=2; len<2*k && minimal; len+=2)
                for (int i=0; i+len<=2*k; ++i)
                    if (bad.count(rename_word(w.substr(i,len)))) {
                        minimal=false;
                        break;
                    }
            if (minimal) bad.insert(w);
        }
    }
    map<string,int> states;
    for (auto &w : bad)
        for (size_t j=0; j<w.size(); ++j) states[w.substr(0,j)]=0;
    int size=0;
    for (auto &[s,num] : states) num=size++;
    T.resize(size);
    for (auto &[s,num] : states) for (int a=0; a<5; ++a) {
        string w=s+char('0'+a);
        Move &edge=T[num][a];
        bool illegal=false;
        for (size_t j=0; j<w.size(); ++j)
            if (bad.count(rename_word(w.substr(j)))) illegal=true;
        if (illegal) continue;
        for (size_t j=w.size(); ; --j) {
            Ren ren;
            string u=rename_word(w.substr(j),&ren);
            if (states.count(u)) edge={states.at(u),ren};
            if (j==0) break;
        }
        require(edge.target>=0,"missing suffix");
    }
    cout << "Minimal patterns up to renaming: " << bad.size() << '\n'
         << "Suffix states: " << size << '\n';
    require(bad.size()==469 && size==1394,"unexpected short-pattern count");
}

Cell read_cell(istream &f) {
    unsigned char a[4];
    f.read(reinterpret_cast<char*>(a),4);
    if (!f) throw runtime_error("short certificate");
    return Cell(a[0]) + (Cell(a[1])<<8) + (Cell(a[2])<<16) + (Cell(a[3])<<24);
}

struct Level {
    int length=0,width=0;
    vector<Cell> value;
    Cell at(int s,int word) const {
        return value.at(size_t(s)*width+word);
    }
};

array<Level,cap+1> layers;
vector<Cell> v;

void load(const char *path) {
    ifstream file(path,ios::binary);
    require(bool(file),"cannot open certificate");
    for (size_t i=0; i<T.size(); ++i) {
        v.push_back(read_cell(file));
        require(v.back()>0,"nonpositive suffix weight");
    }
    require(*max_element(v.begin(),v.end())==v.front(),"start weight is not maximal");
    cout << "Maximum suffix weight at start: " << v.front() << '\n';
    for (int h=1; h<=cap; ++h) {
        auto &L=layers[h];
        L.length=h<6 ? h : 4;
        L.width=1;
        for (int j=0; j<L.length; ++j) L.width*=5;
        L.value.resize(T.size()*L.width);
        for (Cell &c : L.value) c=read_cell(file);
    }
    require(file.get()==EOF,"extra certificate bytes");
}

// Queue descriptor in order, with the last digit always the newest.
struct Descriptor {
    int q[5]{},len;
    Descriptor(int n,int word) : len(n) {
        for (int j=n-1; j>=0; --j,word/=5) q[j]=word%5;
    }
    int last() const { return q[len-1]; }
    int pushed(int c,const Ren &p) const {
        int out=0;
        for (int j=0; j<(len<5?len:3); ++j) out=5*out+p[q[j]];
        return 5*out+p[c];
    }
};

// The only point where the queue is partially unknown. After removing
// the first digit at height >= 6, the first two and last are known.
// Take the maximum separately over every possible next descriptor.
Num after_pop(int h,const Descriptor &d,const Move &e) {
    int s=e.target;
    auto &p=e.p;
    if (h==1) return v[s];
    if (h<6) {
        int z=0;
        for (int j=1; j<h; ++j) z=5*z+p[d.q[j]];
        return layers[h-1].at(s,z);
    }
    int prefix=p[d.q[1]]*5+p[d.q[2]];
    int last=p[d.last()];
    Cell best=0;
    for (int nh=h-1; nh<=(h==cap ? cap : h-1); ++nh) {
        int ways=nh==5 ? 25 : 5;
        for (int mid=0; mid<ways; ++mid) {
            int code=5*(ways*prefix+mid)+last;
            best=max(best,layers[nh].at(s,code));
        }
    }
    return best;
}

void verify() {
    // Each side has at most six terms, each a 32-bit unsigned entry
    // times a coefficient at most 3537. Every intermediate fits in 64 bits.
    Num first=UINT64_MAX, second=UINT64_MAX, rows=0;
    for (int s=0; s<int(T.size()); ++s) {
        Num income=0,charge=3537ULL*v[s];
        for (int c=0; c<5; ++c) {
            const Move &e=T[s][c];
            if (e.target<0) continue;
            income+=1000ULL*v[e.target];
            charge+=500ULL*layers[1].at(e.target,e.p[c]);
        }
        if (income<charge)
            throw runtime_error("outer inequality, s="+to_string(s));
        first=min(first,income-charge);
    }
    for (int h=1; h<=cap; ++h) {
        const auto &L=layers[h];
        const auto &next=layers[min(h+1,cap)];
        for (int s=0; s<int(T.size()); ++s) for (int j=0; j<L.width; ++j) {
            Descriptor d(L.length,j);
            Num allowance=707ULL*L.at(s,j),cost=0;
            for (int c=0; c<5; ++c) {
                const Move &e=T[s][c];
                if (e.target<0) continue;
                int word;
                if (h<6) word=d.pushed(c,e.p);
                else word=125*e.p[d.q[0]]+25*e.p[d.q[1]]+5*e.p[d.q[2]]+e.p[c];
                cost+=(c==d.last()?50ULL:100ULL)*next.at(e.target,word);
            }
            const auto &e=T[s][d.q[0]];
            if (e.target>=0)
                cost+=(h>=2 && d.q[0]==d.q[1]?800ULL:400ULL)*after_pop(h,d,e);
            if (allowance<cost)
                throw runtime_error("queue inequality, h="+to_string(h)+
                                    " s="+to_string(s)+" q="+to_string(j)+
                                    " deficit="+to_string(cost-allowance));
            second=min(second,allowance-cost);
            ++rows;
        }
    }
    cout << "Outer inequalities: " << T.size() << " minimum slack " << first << '\n'
         << "Queue inequalities: " << rows << " minimum slack " << second << '\n'
         << "Verified for growth 3537/1000 and queue rate 707/200\n";
}

int main(int argc, char **argv) {
    try {
        require(argc==2,"Usage: verify_five certificate.bin");
        build_dfa();
        load(argv[1]);
        verify();
    } catch (const exception &x) {
        cerr << x.what() << '\n';
        return 1;
    }
}
