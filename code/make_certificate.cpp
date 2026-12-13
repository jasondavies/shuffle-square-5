// Search for integer weights for the five-letter proof. No floating point.
// The independent verifier uses different indexing and builds the DFA itself.
#include <algorithm>
#include <array>
#include <cassert>
#include <cstdint>
#include <cstdlib>
#include <fstream>
#include <iostream>
#include <map>
#include <vector>

using namespace std;
using U = uint32_t;
using Wide = uint64_t;
using Perm = array<int,5>;
constexpr int S = 1394, top = 12;
constexpr U unit = 1000000000;

struct Edge {
    int to;
    int id;
    Perm p;
};
array<array<Edge,5>,S> edges;
vector<Perm> permutations;
void read_table() {
    int size;
    if (!(cin >> size) || size != S) {
        cerr << "Unexpected state count\n";
        exit(1);
    }
    map<Perm,int> index;
    for (auto &row : edges) for (auto &e : row) {
        cin >> e.to;
        for (int &x : e.p) cin >> x;
        auto sorted = e.p;
        sort(sorted.begin(), sorted.end());
        if (!cin || e.to < -1 || e.to >= S || sorted != Perm{0,1,2,3,4}) {
            cerr << "Invalid state transition\n";
            exit(1);
        }
        auto it = index.emplace(e.p, permutations.size());
        if (it.second) permutations.push_back(e.p);
        e.id = it.first->second;
    }
}

struct Moves {
    vector<int> pop;
    array<vector<int>,5> push;
};

constexpr int power[] = {1,5,25,125,625,3125};
struct Layer {
    int h, width;
    vector<U> values, next, down;
    vector<Moves> moves;

    void init(int height) {
        h = height;
        int k = h < 6 ? h : 4;
        width = power[k];
        values.resize(S * width);
        next.resize(S * width);
        if (h >= 6) down.resize(S * 125);
        // q is a base-5 number, most significant digit first.
        for (const auto &p : permutations) {
            moves.emplace_back();
            auto &m = moves.back();
            for (int q=0; q<width; ++q) {
                int renamed=0;
                for (int b=0; b<k; ++b)
                    renamed += p[q/power[b]%5] * power[b];
                if (q < width/5)
                    m.pop.push_back(renamed % (width/5));
                int keep = h < 5 ? renamed : renamed / power[k-3];
                for (int c=0; c<5; ++c)
                    m.push[c].push_back(5*keep+p[c]);
            }
        }
    }

    // For long queues maximize over every possible forgotten middle.
    // After a pop the known part is two first digits and the last.
    void collapse(const Layer &lo) {
        if (h < 6) return;
        int choices = lo.width / 125;
        for (int i=0; i<S*25; ++i) {
            U *dest = &down[5*i];
            const U *row = &lo.values[5*i*choices];
            copy_n(row,5,dest);
            for (int j=1; j<choices; ++j) for (int a=0; a<5; ++a)
                dest[a] = max(dest[a],row[5*j+a]);
            if (h == top) {
                row = &values[25*i];
                for (int j=0; j<5; ++j) for (int a=0; a<5; ++a)
                    dest[a] = max(dest[a],row[5*j+a]);
            }
        }
    }

    // Sweep in increasing height, reading the old values at the cap.
    // sum[j] is R_s(d)/50 in the notation of the paper. Using the
    // coefficient 706.9 instead of 707 leaves room for rounding.
    void sweep(const Layer &lo, const Layer &hi, const vector<U> &v) {
        collapse(lo);
        int D = width / 5;
        vector<Wide> sum(width);
        for (int s=0; s<S; ++s) {
            for (int a=0; a<5; ++a) {
                const auto &e = edges[s][a];
                if (e.to<0) {
                    fill_n(sum.begin()+a*D,D,0);
                    continue;
                }
                if (h==1) {
                    sum[a]=8ULL*v[e.to];
                    continue;
                }
                const auto &m = moves[e.id];
                const U *row = h<6 ? &lo.values[e.to*D] : &down[e.to*D];
                for (int j=0; j<D; ++j) sum[a*D+j]=8ULL*row[m.pop[j]];
                // The two leading queue letters coincide.
                for (int j=a*D/5; j<(a+1)*D/5; ++j) sum[a*D+j]*=2;
            }
            for (int c=0; c<5; ++c) {
                const auto &e=edges[s][c];
                if (e.to<0) continue;
                const auto &indices=moves[e.id].push[c];
                const U *row=&hi.values[e.to*hi.width];
                for (int j=0; j<width; ++j)
                    sum[j] += Wide(row[indices[j]]) * (c==j%5 ? 1 : 2);
            }
            for (int j=0; j<width; ++j) {
                Wide u = sum[j]*2500/35345+100;
                assert(u < 2ULL*unit);
                next[s*width+j]=U(u);
            }
        }
        values.swap(next);
    }
};
array<Layer,top+1> layers;

void normalize(vector<U> &v) {
    vector<Wide> net(S);
    for (int s=0; s<S; ++s) {
        Wide income=0, cost=0;
        for (int a=0; a<5; ++a) {
            const auto &e=edges[s][a];
            if (e.to<0) continue;
            income += 2ULL*v[e.to];
            cost += layers[1].values[5*e.to+e.p[a]];
        }
        assert(income>cost && income<=12ULL*unit);
        net[s] = income-cost;
    }
    for (int s=0; s<S; ++s) {
        Wide u = net[s]*unit/net[0];
        assert(u <= unit);
        v[s]=U(u);
    }
}

int main(int argc, char **argv) {
    if (argc!=2) {
        cerr << "Usage: make_certificate output.bin < short.table\n";
        return 2;
    }
    read_table();
    vector<U> v(S,unit);
    for (int h=1; h<=top; ++h) layers[h].init(h);
    for (int i=0; i<50; ++i) normalize(v);
    for (int i=1; i<=220; ++i) {
        for (int h=1; h<=top; ++h)
            layers[h].sweep(layers[h-1],layers[min(h+1,top)],v);
        normalize(v);
        if (i%20==0) cerr << "Completed " << i << " sweeps\n";
    }
    ofstream f(argv[1],ios::binary);
    auto save = [&](const vector<U> &xs) {
        for (U x : xs) for (int j=0; j<4; ++j)
            f.put(char((x>>(8*j))&255));
    };
    save(v);
    for (int h=1; h<=top; ++h) save(layers[h].values);
    f.close();
    return f ? 0 : 1;
}
