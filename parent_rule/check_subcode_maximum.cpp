// Read a dimension, target, and the scores of all messages in base-four order.
// A nonzero hull message has score zero. All other scores are parent weights.
#include <algorithm>
#include <iostream>
#include <vector>

class SubspaceSearch {
public:
    SubspaceSearch(int dimension, int target, const std::vector<int>& scores)
        : k(dimension), threshold(target), score(scores), twice(scores.size()) {
        for (int word = 0; word < static_cast<int>(scores.size()); ++word) {
            for (int i = 0; i < k; ++i) {
                int symbol = (word >> (2 * i)) & 3;
                int product = (symbol << 1) ^ ((symbol & 2) ? 7 : 0);
                twice[word] |= product << (2 * i);
            }
        }
    }

    bool has_better_subcode() {
        for (int mask = 0; mask < (1 << k); ++mask) {
            pivots.clear();
            for (int i = 0; i < k; ++i)
                if ((mask >> i) & 1) pivots.push_back(i);
            if (static_cast<int>(pivots.size()) == k - 3 &&
                extend_basis(k - 4, mask, {0})) return true;
        }
        return false;
    }

private:
    int k, threshold;
    const std::vector<int>& score;
    std::vector<int> twice, pivots;

    bool extend_basis(int row, int mask, const std::vector<int>& span) {
        int pivot = pivots[row];
        std::vector<int> choices{1 << (2 * pivot)};
        for (int j = pivot + 1; j < k; ++j) {
            if ((mask >> j) & 1) continue;
            size_t size = choices.size();
            for (int a = 1; a < 4; ++a)
                for (size_t i = 0; i < size; ++i)
                    choices.push_back(choices[i] ^ (a << (2 * j)));
        }
        for (int v : choices) {
            // Every new projective point has one representative in v + span.
            if (std::any_of(span.begin(), span.end(),
                            [&](int u) { return score[v ^ u] <= threshold; })) continue;
            if (row == 0) return true;
            std::vector<int> next(span);
            for (int multiple : {v, twice[v], v ^ twice[v]})
                for (int u : span) next.push_back(u ^ multiple);
            if (extend_basis(row - 1, mask, next)) return true;
        }
        return false;
    }
};

int main() {
    int k, target;
    if (!(std::cin >> k >> target) || k < 4 || k > 9) return 2;
    std::vector<int> scores(1 << (2 * k));
    for (int& score : scores) if (!(std::cin >> score)) return 2;
    return SubspaceSearch(k, target, scores).has_better_subcode() ? 1 : 0;
}
