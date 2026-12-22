// Three-junction block test. After removing J the path is 0,...,m,m+1.
// Postpone all chords to m+1. Only the prefix 0,...,m is held in memory.
#include <array>
#include <bitset>
#include <cstdint>
#include <cstdlib>
#include <iostream>
#include <utility>

using Mask = std::uint32_t;
using Rows = std::array<Mask, 20>;  // fixed runs have m <= 19
Mask bit(int v) { return Mask(1) << v; }
int count(Mask x) { return int(std::bitset<32>(x).count()); }
int first(Mask x) { return count((x & -x) - 1); }  // called only for nonempty sets

struct Search {
    int m, s;
    Mask all, reached = 0;
    Rows adj{}, chords{}, blocked{};
    std::uint64_t nodes = 0;

    Search(int size, int gap) : m(size), s(gap), all(bit(m+1)-1) {
        for (int i = 0; i <= m; ++i) {
            for (int j = 0; j <= m; ++j) {
                if (std::abs(i-j) == 1) adj[i] |= bit(j);
                if (std::abs(i-j) <= s) blocked[i] |= bit(j);
            }
        }
    }

    // Mark every possible end of a long prefix, or stop on a forbidden
    // alternative that can already use the prescribed final edge.
    bool bad_path(int v, Mask left, bool changed) {
        if (count(left) < s) {
            if (v == m && changed) return true;
            reached |= bit(v);
        }
        Mask next = adj[v] & left;
        if (!next) return false;
        const Mask available = left | bit(v);
        int spare = s;  // one future end and at most s-1 omitted vertices
        for (Mask a = left; a; a &= a-1) {
            if (count(adj[first(a)] & available) < 2 && --spare < 0) return false;
        }
        for (; next; next &= next-1) {
            int w = first(next);
            if (bad_path(w, left ^ bit(w), changed || (chords[v] & bit(w)))) return true;
        }
        return false;
    }

    // A parallel displacement of two chord ends in the same direction
    // gives a forbidden path by reversing the middle interval.
    void forbid_pairs(int x, int y) {
        for (int a = -s; a <= s; ++a) {
            if (!a || x+a < 0 || x+a > m) continue;
            for (int b = -s; b <= s; ++b)
                if (a*b > 0 && std::abs(a)+std::abs(b) <= s+1 && y+b >= 0 && y+b <= m)
                    blocked[x+a] |= bit(y+b);
        }
    }

    bool possible(Mask uncovered) {
        ++nodes;
        reached = 0;
        if (bad_path(0, all ^ bit(0), false)) return false;
        Mask need = uncovered & reached;
        if (!need) return true;  // all uncovered vertices can now use m+1

        // In a minimal cover these vertices must remain private ends.
        Mask fixed = chords[0];
        for (int v = 1; v <= m; ++v)
            if (count(chords[v]) >= 2) fixed |= chords[v];

        int x = -1;
        Mask choices = all;
        for (; need; need &= need-1) {
            int v = first(need);
            Mask row = all & ~(fixed | blocked[v]);
            if (!row) return false;
            if (x < 0 || count(row) < count(choices)) {
                x = v;
                choices = row;
            }
        }
        const Rows saved = blocked;
        for (; choices; choices &= choices-1) {
            int y = first(choices);
            forbid_pairs(x, y);
            forbid_pairs(y, x);
            adj[x] |= bit(y);
            adj[y] |= bit(x);
            chords[x] |= bit(y);
            chords[y] |= bit(x);
            if (possible(uncovered & ~(bit(x) | bit(y)))) return true;
            chords[x] ^= bit(y);
            chords[y] ^= bit(x);
            adj[x] ^= bit(y);
            adj[y] ^= bit(x);
            blocked = saved;
        }
        return false;
    }
};

int main() {
    for (auto [s, bound] : {std::pair{2, 14}, std::pair{3, 16}, std::pair{4, 19}}) {
        std::uint64_t total = 0;
        for (int m = 1; m <= bound; ++m) {
            Search search(m, s);
            if (search.possible(search.all ^ bit(0))) {
                std::cerr << "Unexpected cover at s=" << s << " m=" << m << '\n';
                return 1;
            }
            total += search.nodes;
            if (m == bound)
                std::cout << "s=" << s << " excluded m=1.." << m
                          << " nodes at m=" << m << ": " << search.nodes
                          << " total nodes: " << total << '\n';
        }
    }
}
