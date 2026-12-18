module

public import SignUnc.SwarUpperBase
import SignUnc.SwarUpperZone_A_c0
import SignUnc.SwarUpperZone_A_c1
import SignUnc.SwarUpperZone_A_c2
import SignUnc.SwarUpperZone_A_c3
import SignUnc.SwarUpperZone_A_c4
import SignUnc.SwarUpperZone_A_c5
import SignUnc.SwarUpperZone_A_c6
import SignUnc.SwarUpperZone_A_c7
import SignUnc.SwarUpperZone_A_c8
import SignUnc.SwarUpperZone_A_c9
import SignUnc.SwarUpperZone_A_c10
import SignUnc.SwarUpperZone_A_c11
import SignUnc.SwarUpperZone_A_c12
import SignUnc.SwarUpperZone_A_c13
import SignUnc.SwarUpperZone_A_c14
import SignUnc.SwarUpperZone_A_c15
import SignUnc.SwarUpperZone_C_c5

@[expose] public section

namespace SignUnc.Swar

open SignUnc

theorem zone_A_pos : ∀ y : ℝ, (2 * (283 : ℝ) - 1) / (2 * 512) ≤ y → y ≤ (2 * (8192 : ℝ) - 1) / (2 * 512) → 0 < gsum allTriples y := by
  intro y hy1 hy2
  by_cases h0 : y ≤ (2 * (512 : ℝ) - 1) / (2 * 512)
  · exact shard_A_0 y hy1 h0
  have hy1 : (2 * (512 : ℝ) - 1) / (2 * 512) ≤ y := le_of_not_ge h0
  by_cases h1 : y ≤ (2 * (768 : ℝ) - 1) / (2 * 512)
  · exact shard_A_1 y hy1 h1
  have hy1 : (2 * (768 : ℝ) - 1) / (2 * 512) ≤ y := le_of_not_ge h1
  by_cases h2 : y ≤ (2 * (1024 : ℝ) - 1) / (2 * 512)
  · exact shard_A_2 y hy1 h2
  have hy1 : (2 * (1024 : ℝ) - 1) / (2 * 512) ≤ y := le_of_not_ge h2
  by_cases h3 : y ≤ (2 * (1280 : ℝ) - 1) / (2 * 512)
  · exact shard_A_3 y hy1 h3
  have hy1 : (2 * (1280 : ℝ) - 1) / (2 * 512) ≤ y := le_of_not_ge h3
  by_cases h4 : y ≤ (2 * (1536 : ℝ) - 1) / (2 * 512)
  · exact shard_A_4 y hy1 h4
  have hy1 : (2 * (1536 : ℝ) - 1) / (2 * 512) ≤ y := le_of_not_ge h4
  by_cases h5 : y ≤ (2 * (1792 : ℝ) - 1) / (2 * 512)
  · exact shard_A_5 y hy1 h5
  have hy1 : (2 * (1792 : ℝ) - 1) / (2 * 512) ≤ y := le_of_not_ge h5
  by_cases h6 : y ≤ (2 * (2048 : ℝ) - 1) / (2 * 512)
  · exact shard_A_6 y hy1 h6
  have hy1 : (2 * (2048 : ℝ) - 1) / (2 * 512) ≤ y := le_of_not_ge h6
  by_cases h7 : y ≤ (2 * (2304 : ℝ) - 1) / (2 * 512)
  · exact shard_A_7 y hy1 h7
  have hy1 : (2 * (2304 : ℝ) - 1) / (2 * 512) ≤ y := le_of_not_ge h7
  by_cases h8 : y ≤ (2 * (2560 : ℝ) - 1) / (2 * 512)
  · exact shard_A_8 y hy1 h8
  have hy1 : (2 * (2560 : ℝ) - 1) / (2 * 512) ≤ y := le_of_not_ge h8
  by_cases h9 : y ≤ (2 * (2816 : ℝ) - 1) / (2 * 512)
  · exact shard_A_9 y hy1 h9
  have hy1 : (2 * (2816 : ℝ) - 1) / (2 * 512) ≤ y := le_of_not_ge h9
  by_cases h10 : y ≤ (2 * (3072 : ℝ) - 1) / (2 * 512)
  · exact shard_A_10 y hy1 h10
  have hy1 : (2 * (3072 : ℝ) - 1) / (2 * 512) ≤ y := le_of_not_ge h10
  by_cases h11 : y ≤ (2 * (3328 : ℝ) - 1) / (2 * 512)
  · exact shard_A_11 y hy1 h11
  have hy1 : (2 * (3328 : ℝ) - 1) / (2 * 512) ≤ y := le_of_not_ge h11
  by_cases h12 : y ≤ (2 * (3584 : ℝ) - 1) / (2 * 512)
  · exact shard_A_12 y hy1 h12
  have hy1 : (2 * (3584 : ℝ) - 1) / (2 * 512) ≤ y := le_of_not_ge h12
  by_cases h13 : y ≤ (2 * (3840 : ℝ) - 1) / (2 * 512)
  · exact shard_A_13 y hy1 h13
  have hy1 : (2 * (3840 : ℝ) - 1) / (2 * 512) ≤ y := le_of_not_ge h13
  by_cases h14 : y ≤ (2 * (4096 : ℝ) - 1) / (2 * 512)
  · exact shard_A_14 y hy1 h14
  have hy1 : (2 * (4096 : ℝ) - 1) / (2 * 512) ≤ y := le_of_not_ge h14
  by_cases h15 : y ≤ (2 * (4352 : ℝ) - 1) / (2 * 512)
  · exact shard_A_15 y hy1 h15
  have hy1 : (2 * (4352 : ℝ) - 1) / (2 * 512) ≤ y := le_of_not_ge h15
  by_cases h16 : y ≤ (2 * (4608 : ℝ) - 1) / (2 * 512)
  · exact shard_A_16 y hy1 h16
  have hy1 : (2 * (4608 : ℝ) - 1) / (2 * 512) ≤ y := le_of_not_ge h16
  by_cases h17 : y ≤ (2 * (4864 : ℝ) - 1) / (2 * 512)
  · exact shard_A_17 y hy1 h17
  have hy1 : (2 * (4864 : ℝ) - 1) / (2 * 512) ≤ y := le_of_not_ge h17
  by_cases h18 : y ≤ (2 * (5120 : ℝ) - 1) / (2 * 512)
  · exact shard_A_18 y hy1 h18
  have hy1 : (2 * (5120 : ℝ) - 1) / (2 * 512) ≤ y := le_of_not_ge h18
  by_cases h19 : y ≤ (2 * (5376 : ℝ) - 1) / (2 * 512)
  · exact shard_A_19 y hy1 h19
  have hy1 : (2 * (5376 : ℝ) - 1) / (2 * 512) ≤ y := le_of_not_ge h19
  by_cases h20 : y ≤ (2 * (5632 : ℝ) - 1) / (2 * 512)
  · exact shard_A_20 y hy1 h20
  have hy1 : (2 * (5632 : ℝ) - 1) / (2 * 512) ≤ y := le_of_not_ge h20
  by_cases h21 : y ≤ (2 * (5888 : ℝ) - 1) / (2 * 512)
  · exact shard_A_21 y hy1 h21
  have hy1 : (2 * (5888 : ℝ) - 1) / (2 * 512) ≤ y := le_of_not_ge h21
  by_cases h22 : y ≤ (2 * (6144 : ℝ) - 1) / (2 * 512)
  · exact shard_A_22 y hy1 h22
  have hy1 : (2 * (6144 : ℝ) - 1) / (2 * 512) ≤ y := le_of_not_ge h22
  by_cases h23 : y ≤ (2 * (6400 : ℝ) - 1) / (2 * 512)
  · exact shard_A_23 y hy1 h23
  have hy1 : (2 * (6400 : ℝ) - 1) / (2 * 512) ≤ y := le_of_not_ge h23
  by_cases h24 : y ≤ (2 * (6656 : ℝ) - 1) / (2 * 512)
  · exact shard_A_24 y hy1 h24
  have hy1 : (2 * (6656 : ℝ) - 1) / (2 * 512) ≤ y := le_of_not_ge h24
  by_cases h25 : y ≤ (2 * (6912 : ℝ) - 1) / (2 * 512)
  · exact shard_A_25 y hy1 h25
  have hy1 : (2 * (6912 : ℝ) - 1) / (2 * 512) ≤ y := le_of_not_ge h25
  by_cases h26 : y ≤ (2 * (7168 : ℝ) - 1) / (2 * 512)
  · exact shard_A_26 y hy1 h26
  have hy1 : (2 * (7168 : ℝ) - 1) / (2 * 512) ≤ y := le_of_not_ge h26
  by_cases h27 : y ≤ (2 * (7424 : ℝ) - 1) / (2 * 512)
  · exact shard_A_27 y hy1 h27
  have hy1 : (2 * (7424 : ℝ) - 1) / (2 * 512) ≤ y := le_of_not_ge h27
  by_cases h28 : y ≤ (2 * (7680 : ℝ) - 1) / (2 * 512)
  · exact shard_A_28 y hy1 h28
  have hy1 : (2 * (7680 : ℝ) - 1) / (2 * 512) ≤ y := le_of_not_ge h28
  by_cases h29 : y ≤ (2 * (7936 : ℝ) - 1) / (2 * 512)
  · exact shard_A_29 y hy1 h29
  have hy1 : (2 * (7936 : ℝ) - 1) / (2 * 512) ≤ y := le_of_not_ge h29
  exact shard_A_30 y hy1 hy2

end SignUnc.Swar
