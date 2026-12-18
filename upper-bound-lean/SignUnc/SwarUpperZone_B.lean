module

public import SignUnc.SwarUpperBase
import SignUnc.SwarUpperZone_B_c0
import SignUnc.SwarUpperZone_B_c1
import SignUnc.SwarUpperZone_B_c2
import SignUnc.SwarUpperZone_A

@[expose] public section

namespace SignUnc.Swar

open SignUnc

theorem zone_B_pos : ∀ y : ℝ, (2 * (1024 : ℝ) - 1) / (2 * 64) ≤ y → y ≤ (2 * (4096 : ℝ) - 1) / (2 * 64) → 0 < gsum allTriples y := by
  intro y hy1 hy2
  by_cases h0 : y ≤ (2 * (1280 : ℝ) - 1) / (2 * 64)
  · exact shard_B_0 y hy1 h0
  have hy1 : (2 * (1280 : ℝ) - 1) / (2 * 64) ≤ y := le_of_not_ge h0
  by_cases h1 : y ≤ (2 * (1536 : ℝ) - 1) / (2 * 64)
  · exact shard_B_1 y hy1 h1
  have hy1 : (2 * (1536 : ℝ) - 1) / (2 * 64) ≤ y := le_of_not_ge h1
  by_cases h2 : y ≤ (2 * (1792 : ℝ) - 1) / (2 * 64)
  · exact shard_B_2 y hy1 h2
  have hy1 : (2 * (1792 : ℝ) - 1) / (2 * 64) ≤ y := le_of_not_ge h2
  by_cases h3 : y ≤ (2 * (2048 : ℝ) - 1) / (2 * 64)
  · exact shard_B_3 y hy1 h3
  have hy1 : (2 * (2048 : ℝ) - 1) / (2 * 64) ≤ y := le_of_not_ge h3
  by_cases h4 : y ≤ (2 * (2304 : ℝ) - 1) / (2 * 64)
  · exact shard_B_4 y hy1 h4
  have hy1 : (2 * (2304 : ℝ) - 1) / (2 * 64) ≤ y := le_of_not_ge h4
  by_cases h5 : y ≤ (2 * (2560 : ℝ) - 1) / (2 * 64)
  · exact shard_B_5 y hy1 h5
  have hy1 : (2 * (2560 : ℝ) - 1) / (2 * 64) ≤ y := le_of_not_ge h5
  by_cases h6 : y ≤ (2 * (2816 : ℝ) - 1) / (2 * 64)
  · exact shard_B_6 y hy1 h6
  have hy1 : (2 * (2816 : ℝ) - 1) / (2 * 64) ≤ y := le_of_not_ge h6
  by_cases h7 : y ≤ (2 * (3072 : ℝ) - 1) / (2 * 64)
  · exact shard_B_7 y hy1 h7
  have hy1 : (2 * (3072 : ℝ) - 1) / (2 * 64) ≤ y := le_of_not_ge h7
  by_cases h8 : y ≤ (2 * (3328 : ℝ) - 1) / (2 * 64)
  · exact shard_B_8 y hy1 h8
  have hy1 : (2 * (3328 : ℝ) - 1) / (2 * 64) ≤ y := le_of_not_ge h8
  by_cases h9 : y ≤ (2 * (3584 : ℝ) - 1) / (2 * 64)
  · exact shard_B_9 y hy1 h9
  have hy1 : (2 * (3584 : ℝ) - 1) / (2 * 64) ≤ y := le_of_not_ge h9
  by_cases h10 : y ≤ (2 * (3840 : ℝ) - 1) / (2 * 64)
  · exact shard_B_10 y hy1 h10
  have hy1 : (2 * (3840 : ℝ) - 1) / (2 * 64) ≤ y := le_of_not_ge h10
  exact shard_B_11 y hy1 hy2

end SignUnc.Swar
