module

public import SignUnc.SwarUpperBase
import SignUnc.SwarUpperZone_C_c0
import SignUnc.SwarUpperZone_C_c1
import SignUnc.SwarUpperZone_C_c2
import SignUnc.SwarUpperZone_C_c3
import SignUnc.SwarUpperZone_C_c4
import SignUnc.SwarUpperZone_C_c5
import SignUnc.SwarUpperSp_A

@[expose] public section

namespace SignUnc.Swar

open SignUnc

theorem zone_C_pos : ∀ y : ℝ, (2 * (2048 : ℝ) - 1) / (2 * 32) ≤ y → y ≤ (2 * (7169 : ℝ) - 1) / (2 * 32) → 0 < gsum allTriples y := by
  intro y hy1 hy2
  by_cases h0 : y ≤ (2 * (2304 : ℝ) - 1) / (2 * 32)
  · exact shard_C_0 y hy1 h0
  have hy1 : (2 * (2304 : ℝ) - 1) / (2 * 32) ≤ y := le_of_not_ge h0
  by_cases h1 : y ≤ (2 * (2560 : ℝ) - 1) / (2 * 32)
  · exact shard_C_1 y hy1 h1
  have hy1 : (2 * (2560 : ℝ) - 1) / (2 * 32) ≤ y := le_of_not_ge h1
  by_cases h2 : y ≤ (2 * (2816 : ℝ) - 1) / (2 * 32)
  · exact shard_C_2 y hy1 h2
  have hy1 : (2 * (2816 : ℝ) - 1) / (2 * 32) ≤ y := le_of_not_ge h2
  by_cases h3 : y ≤ (2 * (3072 : ℝ) - 1) / (2 * 32)
  · exact shard_C_3 y hy1 h3
  have hy1 : (2 * (3072 : ℝ) - 1) / (2 * 32) ≤ y := le_of_not_ge h3
  by_cases h4 : y ≤ (2 * (3328 : ℝ) - 1) / (2 * 32)
  · exact shard_C_4 y hy1 h4
  have hy1 : (2 * (3328 : ℝ) - 1) / (2 * 32) ≤ y := le_of_not_ge h4
  by_cases h5 : y ≤ (2 * (3584 : ℝ) - 1) / (2 * 32)
  · exact shard_C_5 y hy1 h5
  have hy1 : (2 * (3584 : ℝ) - 1) / (2 * 32) ≤ y := le_of_not_ge h5
  by_cases h6 : y ≤ (2 * (3840 : ℝ) - 1) / (2 * 32)
  · exact shard_C_6 y hy1 h6
  have hy1 : (2 * (3840 : ℝ) - 1) / (2 * 32) ≤ y := le_of_not_ge h6
  by_cases h7 : y ≤ (2 * (4096 : ℝ) - 1) / (2 * 32)
  · exact shard_C_7 y hy1 h7
  have hy1 : (2 * (4096 : ℝ) - 1) / (2 * 32) ≤ y := le_of_not_ge h7
  by_cases h8 : y ≤ (2 * (4352 : ℝ) - 1) / (2 * 32)
  · exact shard_C_8 y hy1 h8
  have hy1 : (2 * (4352 : ℝ) - 1) / (2 * 32) ≤ y := le_of_not_ge h8
  by_cases h9 : y ≤ (2 * (4608 : ℝ) - 1) / (2 * 32)
  · exact shard_C_9 y hy1 h9
  have hy1 : (2 * (4608 : ℝ) - 1) / (2 * 32) ≤ y := le_of_not_ge h9
  by_cases h10 : y ≤ (2 * (4864 : ℝ) - 1) / (2 * 32)
  · exact shard_C_10 y hy1 h10
  have hy1 : (2 * (4864 : ℝ) - 1) / (2 * 32) ≤ y := le_of_not_ge h10
  by_cases h11 : y ≤ (2 * (5120 : ℝ) - 1) / (2 * 32)
  · exact shard_C_11 y hy1 h11
  have hy1 : (2 * (5120 : ℝ) - 1) / (2 * 32) ≤ y := le_of_not_ge h11
  by_cases h12 : y ≤ (2 * (5376 : ℝ) - 1) / (2 * 32)
  · exact shard_C_12 y hy1 h12
  have hy1 : (2 * (5376 : ℝ) - 1) / (2 * 32) ≤ y := le_of_not_ge h12
  by_cases h13 : y ≤ (2 * (5632 : ℝ) - 1) / (2 * 32)
  · exact shard_C_13 y hy1 h13
  have hy1 : (2 * (5632 : ℝ) - 1) / (2 * 32) ≤ y := le_of_not_ge h13
  by_cases h14 : y ≤ (2 * (5888 : ℝ) - 1) / (2 * 32)
  · exact shard_C_14 y hy1 h14
  have hy1 : (2 * (5888 : ℝ) - 1) / (2 * 32) ≤ y := le_of_not_ge h14
  by_cases h15 : y ≤ (2 * (6144 : ℝ) - 1) / (2 * 32)
  · exact shard_C_15 y hy1 h15
  have hy1 : (2 * (6144 : ℝ) - 1) / (2 * 32) ≤ y := le_of_not_ge h15
  by_cases h16 : y ≤ (2 * (6400 : ℝ) - 1) / (2 * 32)
  · exact shard_C_16 y hy1 h16
  have hy1 : (2 * (6400 : ℝ) - 1) / (2 * 32) ≤ y := le_of_not_ge h16
  by_cases h17 : y ≤ (2 * (6656 : ℝ) - 1) / (2 * 32)
  · exact shard_C_17 y hy1 h17
  have hy1 : (2 * (6656 : ℝ) - 1) / (2 * 32) ≤ y := le_of_not_ge h17
  by_cases h18 : y ≤ (2 * (6912 : ℝ) - 1) / (2 * 32)
  · exact shard_C_18 y hy1 h18
  have hy1 : (2 * (6912 : ℝ) - 1) / (2 * 32) ≤ y := le_of_not_ge h18
  by_cases h19 : y ≤ (2 * (7168 : ℝ) - 1) / (2 * 32)
  · exact shard_C_19 y hy1 h19
  have hy1 : (2 * (7168 : ℝ) - 1) / (2 * 32) ≤ y := le_of_not_ge h19
  exact shard_C_20 y hy1 hy2

end SignUnc.Swar
