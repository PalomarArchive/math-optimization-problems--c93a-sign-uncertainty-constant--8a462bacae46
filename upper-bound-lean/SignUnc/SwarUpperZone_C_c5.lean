module

public import SignUnc.SwarUpperBase
import SignUnc.SwarUpperZone_C_om
import SUCert.SwarZone_C_20
import SignUnc.SwarUpperZone_A_c12

@[expose] public section

namespace SignUnc.Swar

open Finset BigOperators Real SignUnc SignUnc.Chk Ival.Ball

private lemma shard_C_20_sp {j t : ℕ} (_hj1 : 7168 ≤ j) (_ht : t < 1) (_ht_eq : t = j - 7168) :
    ∀ i < 15, (laneInt 80 (zone_C_20_bs.getD i (0, 0)).1 (zone_C_20_bs.getD i (0, 0)).2 t : ℝ) = (0 : ℝ) := by
  intro i hi; match i with
  | 0 => simp [zone_C_20_bs, laneInt, lane_zero]
  | 1 => simp [zone_C_20_bs, laneInt, lane_zero]
  | 2 => simp [zone_C_20_bs, laneInt, lane_zero]
  | 3 => simp [zone_C_20_bs, laneInt, lane_zero]
  | 4 => simp [zone_C_20_bs, laneInt, lane_zero]
  | 5 => simp [zone_C_20_bs, laneInt, lane_zero]
  | 6 => simp [zone_C_20_bs, laneInt, lane_zero]
  | 7 => simp [zone_C_20_bs, laneInt, lane_zero]
  | 8 => simp [zone_C_20_bs, laneInt, lane_zero]
  | 9 => simp [zone_C_20_bs, laneInt, lane_zero]
  | 10 => simp [zone_C_20_bs, laneInt, lane_zero]
  | 11 => simp [zone_C_20_bs, laneInt, lane_zero]
  | 12 => simp [zone_C_20_bs, laneInt, lane_zero]
  | 13 => simp [zone_C_20_bs, laneInt, lane_zero]
  | 14 => simp [zone_C_20_bs, laneInt, lane_zero]
  | _ + 15 => omega

lemma shard_C_20 : ∀ y : ℝ, (2 * (7168 : ℝ) - 1) / (2 * 32) ≤ y → y ≤ (2 * (7169 : ℝ) - 1) / (2 * 32) → 0 < gsum allTriples y := by
  refine grid_cover_pos (Q := 32) (j0 := 7168) (j1 := 7169) (by omega) (by omega) fun j hj1 hj2 u hu => ?_
  set t := j - 7168 with ht_def
  have ht : t < 1 := by omega
  push_cast
  set y := (j : ℝ) / 32 + u / (2 * 32) with hy_def
  have hy_ge : (2 * (7168 : ℝ) - 1) / (2 * 32) ≤ y := by (have hjR : (7168 : ℝ) ≤ j := by exact_mod_cast hj1); rw [abs_le] at hu; dsimp [y]; linarith only [hjR, hu.1]
  have hck := checkZoneShard_sound 80 22706439838038334406720595948 8 1 zone_C_20_bs _ zone_C_20_fs zone_C_20_ok t ht hu
  have hsum_sp := shard_C_20_sp hj1 ht ht_def
  have hlen_bs : zone_C_20_bs.length = 14 + 1 := rfl
  push_cast at hck
  simp only [hlen_bs, List.map_map, Function.comp_def, Int.cast_sum, Int.cast_mul, apply_ite Int.cast, Int.cast_zero, show (18446744073709551616 : ℝ) = 2 ^ 64 by norm_num] at hck
  rw [zone_poly_split 14 (fun i => (laneInt 80 (zone_C_20_bs.getD i (0, 0)).1 (zone_C_20_bs.getD i (0, 0)).2 t : ℝ)) _ zone_C_20_fs t u] at hck
  have hsp_rew : ∑ i ∈ range (14 + 1), (laneInt 80 (zone_C_20_bs.getD i (0, 0)).1 (zone_C_20_bs.getD i (0, 0)).2 t : ℝ) / 2 ^ 64 * u ^ i = (0 : ℝ) := by
    refine Finset.sum_eq_zero fun i hi => by rw [hsum_sp i (Finset.mem_range.mp hi)]; ring
  have hg_eq := allTriples_eq_C y
  have hcTf := cT_ft_abs_le (y := y) (by linarith only [hy_ge])
  rw [z_C_20_tf_eq] at hck
  have htf_l : (lane 80 (sliceL 80 2048 1 tf_zoneC) t : ℝ) / 2 ^ 64 - ((5327 : ℝ) / 50000000000000000000) ≤ ((1082747501 : ℝ) / 140737488355328) * gb (1 / 1024) 220 y := by
    rw [lane_sliceL 80 2048 1 tf_zoneC t ht, show 2048 + t = j - 5120 by omega, tf_zoneC_lane j (by omega) (by omega)]
    rw [show y = (j : ℝ) / 32 + 1 / (2 * 32) * u by dsimp [y]; ring]
    exact tail_floor_lower (Q := 32) (j := j) (jT := 7040) (by norm_num) (by norm_num) (by omega) (by positivity) (by norm_num) hu (by norm_num) (tf_half_sound _ (by omega))
  have hsp0 := sp_om_C_0 (y := y) (by linarith only [hy_ge])
  have hft0 := ft_om_C_0 (y := y) (by linarith only [hy_ge])
  have hsp1 := sp_post_C_1 (y := y) (by linarith only [hy_ge])
  have hft1 := ft_om_C_1 (y := y) (by linarith only [hy_ge])
  have hsp2 := sp_post_C_2 (y := y) (by linarith only [hy_ge])
  have hft2 := ft_om_C_2 (y := y) (by linarith only [hy_ge])
  have hsp3 := sp_post_C_3 (y := y) (by linarith only [hy_ge])
  have hft3 := ft_om_C_3 (y := y) (by linarith only [hy_ge])
  have hsp4 := sp_post_C_4 (y := y) (by linarith only [hy_ge])
  have hft4 := ft_om_C_4 (y := y) (by linarith only [hy_ge])
  have hsp5 := sp_post_C_5 (y := y) (by linarith only [hy_ge])
  have hft5 := ft_om_C_5 (y := y) (by linarith only [hy_ge])
  have hsp6 := sp_post_C_6 (y := y) (by linarith only [hy_ge])
  have hft6 := ft_om_C_6 (y := y) (by linarith only [hy_ge])
  have hsp7 := sp_om_C_7 (y := y) (by linarith only [hy_ge])
  have hft7 := ft_om_C_7 (y := y) (by linarith only [hy_ge])
  have hsp8 := sp_om_C_8 (y := y) (by linarith only [hy_ge])
  have hft8 := ft_om_C_8 (y := y) (by linarith only [hy_ge])
  have hsp9 := sp_om_C_9 (y := y) (by linarith only [hy_ge])
  have hft9 := ft_om_C_9 (y := y) (by linarith only [hy_ge])
  have hsp10 := sp_om_C_10 (y := y) (by linarith only [hy_ge])
  have hft10 := ft_om_C_10 (y := y) (by linarith only [hy_ge])
  have hsp11 := sp_om_C_11 (y := y) (by linarith only [hy_ge])
  have hft11 := ft_om_C_11 (y := y) (by linarith only [hy_ge])
  simp only [zone_C_20_fs, List.map_nil, List.sum_nil, add_zero] at hck
  rw [hsp_rew] at hck
  linarith only [hck, hg_eq, htf_l, (abs_le.mp hcTf).1, (abs_le.mp hsp0).1, (abs_le.mp hft0).1, (abs_le.mp hsp1).1, (abs_le.mp hft1).1, (abs_le.mp hsp2).1, (abs_le.mp hft2).1, (abs_le.mp hsp3).1, (abs_le.mp hft3).1, (abs_le.mp hsp4).1, (abs_le.mp hft4).1, (abs_le.mp hsp5).1, (abs_le.mp hft5).1, (abs_le.mp hsp6).1, (abs_le.mp hft6).1, (abs_le.mp hsp7).1, (abs_le.mp hft7).1, (abs_le.mp hsp8).1, (abs_le.mp hft8).1, (abs_le.mp hsp9).1, (abs_le.mp hft9).1, (abs_le.mp hsp10).1, (abs_le.mp hft10).1, (abs_le.mp hsp11).1, (abs_le.mp hft11).1]

end SignUnc.Swar
