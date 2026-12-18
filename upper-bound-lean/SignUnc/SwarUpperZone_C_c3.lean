module

public import SignUnc.SwarUpperBase
import SignUnc.SwarUpperZone_C_om
import SignUnc.SwarUpperSp_C_2
import SignUnc.SwarUpperSp_C_3
import SignUnc.SwarUpperSp_C_4
import SignUnc.SwarUpperSp_C_5
import SignUnc.SwarUpperSp_C_6
import SUCert.SwarZone_C_12
import SUCert.SwarZone_C_13
import SUCert.SwarZone_C_14
import SUCert.SwarZone_C_15
import SignUnc.SwarUpperZone_A_c7

@[expose] public section

namespace SignUnc.Swar

open Finset BigOperators Real SignUnc SignUnc.Chk Ival.Ball

private lemma shard_C_12_sp {j t : ℕ} (_hj1 : 5120 ≤ j) (_ht : t < 256) (_ht_eq : t = j - 5120) :
    ∀ i < 15, (laneInt 80 (zone_C_12_bs.getD i (0, 0)).1 (zone_C_12_bs.getD i (0, 0)).2 t : ℝ) = (if i < 10 then (laneInt 80 (sp_C_2_BpFn i) (sp_C_2_BmFn i) (j - 2048) : ℝ) else 0) + (if i < 12 then (laneInt 80 (sp_C_3_BpFn i) (sp_C_3_BmFn i) (j - 2048) : ℝ) else 0) + (if i < 13 then (laneInt 80 (sp_C_4_BpFn i) (sp_C_4_BmFn i) (j - 2048) : ℝ) else 0) + (if i < 15 then (laneInt 80 (sp_C_5_BpFn i) (sp_C_5_BmFn i) (j - 2048) : ℝ) else 0) + (if i < 15 then (laneInt 80 (sp_C_6_BpFn i) (sp_C_6_BmFn i) (j - 2048) : ℝ) else 0) := by
  intro i hi; match i with
  | 0 =>
    have hsl := sum_list_laneInt (W := 80) (B := 74) (by omega) [(sliceL 80 3072 256 sp_C_2_Bp_0, sliceL 80 3072 256 sp_C_2_Bm_0), (sliceL 80 3072 256 sp_C_3_Bp_0, sliceL 80 3072 256 sp_C_3_Bm_0), (sliceL 80 3072 256 sp_C_4_Bp_0, sliceL 80 3072 256 sp_C_4_Bm_0), (sliceL 80 3072 256 sp_C_5_Bp_0, sliceL 80 3072 256 sp_C_5_Bm_0), (sliceL 80 3072 256 sp_C_6_Bp_0, sliceL 80 3072 256 sp_C_6_Bm_0)] (by norm_num) (fun pm hpm => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hpm
      rcases hpm with rfl | rfl | rfl | rfl | rfl
      · exact fun m => ⟨lane_sliceL_lt (fun k _ => (sp_C_2_B_bd 0 _).1) m, lane_sliceL_lt (fun k _ => (sp_C_2_B_bd 0 _).2) m⟩
      · exact fun m => ⟨lane_sliceL_lt (fun k _ => (sp_C_3_B_bd 0 _).1) m, lane_sliceL_lt (fun k _ => (sp_C_3_B_bd 0 _).2) m⟩
      · exact fun m => ⟨lane_sliceL_lt (fun k _ => (sp_C_4_B_bd 0 _).1) m, lane_sliceL_lt (fun k _ => (sp_C_4_B_bd 0 _).2) m⟩
      · exact fun m => ⟨lane_sliceL_lt (fun k _ => (sp_C_5_B_bd 0 _).1) m, lane_sliceL_lt (fun k _ => (sp_C_5_B_bd 0 _).2) m⟩
      · exact fun m => ⟨lane_sliceL_lt (fun k _ => (sp_C_6_B_bd 0 _).1) m, lane_sliceL_lt (fun k _ => (sp_C_6_B_bd 0 _).2) m⟩) t
    have heq : (laneInt 80 (zone_C_12_bs.getD 0 (0, 0)).1 (zone_C_12_bs.getD 0 (0, 0)).2 t : ℝ) = (([(sliceL 80 3072 256 sp_C_2_Bp_0, sliceL 80 3072 256 sp_C_2_Bm_0), (sliceL 80 3072 256 sp_C_3_Bp_0, sliceL 80 3072 256 sp_C_3_Bm_0), (sliceL 80 3072 256 sp_C_4_Bp_0, sliceL 80 3072 256 sp_C_4_Bm_0), (sliceL 80 3072 256 sp_C_5_Bp_0, sliceL 80 3072 256 sp_C_5_Bm_0), (sliceL 80 3072 256 sp_C_6_Bp_0, sliceL 80 3072 256 sp_C_6_Bm_0)].map fun pm => laneInt 80 pm.1 pm.2 t).sum : ℝ) := by change (laneInt 80 z_C_12_bp_0 z_C_12_bm_0 t : ℝ) = _; rw [z_C_12_bp_0_eq, z_C_12_bm_0_eq]; exact_mod_cast hsl
    rw [heq]; simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, Int.cast_add, laneInt_sliceL 80 3072 256 _ _ t _ht, show 3072 + t = j - 2048 by omega, sp_C_2_BpFn, sp_C_2_BmFn, sp_C_3_BpFn, sp_C_3_BmFn, sp_C_4_BpFn, sp_C_4_BmFn, sp_C_5_BpFn, sp_C_5_BmFn, sp_C_6_BpFn, sp_C_6_BmFn]; norm_num; ring
  | 1 =>
    have hsl := sum_list_laneInt (W := 80) (B := 74) (by omega) [(sliceL 80 3072 256 sp_C_2_Bp_1, sliceL 80 3072 256 sp_C_2_Bm_1), (sliceL 80 3072 256 sp_C_3_Bp_1, sliceL 80 3072 256 sp_C_3_Bm_1), (sliceL 80 3072 256 sp_C_4_Bp_1, sliceL 80 3072 256 sp_C_4_Bm_1), (sliceL 80 3072 256 sp_C_5_Bp_1, sliceL 80 3072 256 sp_C_5_Bm_1), (sliceL 80 3072 256 sp_C_6_Bp_1, sliceL 80 3072 256 sp_C_6_Bm_1)] (by norm_num) (fun pm hpm => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hpm
      rcases hpm with rfl | rfl | rfl | rfl | rfl
      · exact fun m => ⟨lane_sliceL_lt (fun k _ => (sp_C_2_B_bd 1 _).1) m, lane_sliceL_lt (fun k _ => (sp_C_2_B_bd 1 _).2) m⟩
      · exact fun m => ⟨lane_sliceL_lt (fun k _ => (sp_C_3_B_bd 1 _).1) m, lane_sliceL_lt (fun k _ => (sp_C_3_B_bd 1 _).2) m⟩
      · exact fun m => ⟨lane_sliceL_lt (fun k _ => (sp_C_4_B_bd 1 _).1) m, lane_sliceL_lt (fun k _ => (sp_C_4_B_bd 1 _).2) m⟩
      · exact fun m => ⟨lane_sliceL_lt (fun k _ => (sp_C_5_B_bd 1 _).1) m, lane_sliceL_lt (fun k _ => (sp_C_5_B_bd 1 _).2) m⟩
      · exact fun m => ⟨lane_sliceL_lt (fun k _ => (sp_C_6_B_bd 1 _).1) m, lane_sliceL_lt (fun k _ => (sp_C_6_B_bd 1 _).2) m⟩) t
    have heq : (laneInt 80 (zone_C_12_bs.getD 1 (0, 0)).1 (zone_C_12_bs.getD 1 (0, 0)).2 t : ℝ) = (([(sliceL 80 3072 256 sp_C_2_Bp_1, sliceL 80 3072 256 sp_C_2_Bm_1), (sliceL 80 3072 256 sp_C_3_Bp_1, sliceL 80 3072 256 sp_C_3_Bm_1), (sliceL 80 3072 256 sp_C_4_Bp_1, sliceL 80 3072 256 sp_C_4_Bm_1), (sliceL 80 3072 256 sp_C_5_Bp_1, sliceL 80 3072 256 sp_C_5_Bm_1), (sliceL 80 3072 256 sp_C_6_Bp_1, sliceL 80 3072 256 sp_C_6_Bm_1)].map fun pm => laneInt 80 pm.1 pm.2 t).sum : ℝ) := by change (laneInt 80 z_C_12_bp_1 z_C_12_bm_1 t : ℝ) = _; rw [z_C_12_bp_1_eq, z_C_12_bm_1_eq]; exact_mod_cast hsl
    rw [heq]; simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, Int.cast_add, laneInt_sliceL 80 3072 256 _ _ t _ht, show 3072 + t = j - 2048 by omega, sp_C_2_BpFn, sp_C_2_BmFn, sp_C_3_BpFn, sp_C_3_BmFn, sp_C_4_BpFn, sp_C_4_BmFn, sp_C_5_BpFn, sp_C_5_BmFn, sp_C_6_BpFn, sp_C_6_BmFn]; norm_num; ring
  | 2 =>
    have hsl := sum_list_laneInt (W := 80) (B := 74) (by omega) [(sliceL 80 3072 256 sp_C_2_Bp_2, sliceL 80 3072 256 sp_C_2_Bm_2), (sliceL 80 3072 256 sp_C_3_Bp_2, sliceL 80 3072 256 sp_C_3_Bm_2), (sliceL 80 3072 256 sp_C_4_Bp_2, sliceL 80 3072 256 sp_C_4_Bm_2), (sliceL 80 3072 256 sp_C_5_Bp_2, sliceL 80 3072 256 sp_C_5_Bm_2), (sliceL 80 3072 256 sp_C_6_Bp_2, sliceL 80 3072 256 sp_C_6_Bm_2)] (by norm_num) (fun pm hpm => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hpm
      rcases hpm with rfl | rfl | rfl | rfl | rfl
      · exact fun m => ⟨lane_sliceL_lt (fun k _ => (sp_C_2_B_bd 2 _).1) m, lane_sliceL_lt (fun k _ => (sp_C_2_B_bd 2 _).2) m⟩
      · exact fun m => ⟨lane_sliceL_lt (fun k _ => (sp_C_3_B_bd 2 _).1) m, lane_sliceL_lt (fun k _ => (sp_C_3_B_bd 2 _).2) m⟩
      · exact fun m => ⟨lane_sliceL_lt (fun k _ => (sp_C_4_B_bd 2 _).1) m, lane_sliceL_lt (fun k _ => (sp_C_4_B_bd 2 _).2) m⟩
      · exact fun m => ⟨lane_sliceL_lt (fun k _ => (sp_C_5_B_bd 2 _).1) m, lane_sliceL_lt (fun k _ => (sp_C_5_B_bd 2 _).2) m⟩
      · exact fun m => ⟨lane_sliceL_lt (fun k _ => (sp_C_6_B_bd 2 _).1) m, lane_sliceL_lt (fun k _ => (sp_C_6_B_bd 2 _).2) m⟩) t
    have heq : (laneInt 80 (zone_C_12_bs.getD 2 (0, 0)).1 (zone_C_12_bs.getD 2 (0, 0)).2 t : ℝ) = (([(sliceL 80 3072 256 sp_C_2_Bp_2, sliceL 80 3072 256 sp_C_2_Bm_2), (sliceL 80 3072 256 sp_C_3_Bp_2, sliceL 80 3072 256 sp_C_3_Bm_2), (sliceL 80 3072 256 sp_C_4_Bp_2, sliceL 80 3072 256 sp_C_4_Bm_2), (sliceL 80 3072 256 sp_C_5_Bp_2, sliceL 80 3072 256 sp_C_5_Bm_2), (sliceL 80 3072 256 sp_C_6_Bp_2, sliceL 80 3072 256 sp_C_6_Bm_2)].map fun pm => laneInt 80 pm.1 pm.2 t).sum : ℝ) := by change (laneInt 80 z_C_12_bp_2 z_C_12_bm_2 t : ℝ) = _; rw [z_C_12_bp_2_eq, z_C_12_bm_2_eq]; exact_mod_cast hsl
    rw [heq]; simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, Int.cast_add, laneInt_sliceL 80 3072 256 _ _ t _ht, show 3072 + t = j - 2048 by omega, sp_C_2_BpFn, sp_C_2_BmFn, sp_C_3_BpFn, sp_C_3_BmFn, sp_C_4_BpFn, sp_C_4_BmFn, sp_C_5_BpFn, sp_C_5_BmFn, sp_C_6_BpFn, sp_C_6_BmFn]; norm_num; ring
  | 3 =>
    have hsl := sum_list_laneInt (W := 80) (B := 74) (by omega) [(sliceL 80 3072 256 sp_C_2_Bp_3, sliceL 80 3072 256 sp_C_2_Bm_3), (sliceL 80 3072 256 sp_C_3_Bp_3, sliceL 80 3072 256 sp_C_3_Bm_3), (sliceL 80 3072 256 sp_C_4_Bp_3, sliceL 80 3072 256 sp_C_4_Bm_3), (sliceL 80 3072 256 sp_C_5_Bp_3, sliceL 80 3072 256 sp_C_5_Bm_3), (sliceL 80 3072 256 sp_C_6_Bp_3, sliceL 80 3072 256 sp_C_6_Bm_3)] (by norm_num) (fun pm hpm => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hpm
      rcases hpm with rfl | rfl | rfl | rfl | rfl
      · exact fun m => ⟨lane_sliceL_lt (fun k _ => (sp_C_2_B_bd 3 _).1) m, lane_sliceL_lt (fun k _ => (sp_C_2_B_bd 3 _).2) m⟩
      · exact fun m => ⟨lane_sliceL_lt (fun k _ => (sp_C_3_B_bd 3 _).1) m, lane_sliceL_lt (fun k _ => (sp_C_3_B_bd 3 _).2) m⟩
      · exact fun m => ⟨lane_sliceL_lt (fun k _ => (sp_C_4_B_bd 3 _).1) m, lane_sliceL_lt (fun k _ => (sp_C_4_B_bd 3 _).2) m⟩
      · exact fun m => ⟨lane_sliceL_lt (fun k _ => (sp_C_5_B_bd 3 _).1) m, lane_sliceL_lt (fun k _ => (sp_C_5_B_bd 3 _).2) m⟩
      · exact fun m => ⟨lane_sliceL_lt (fun k _ => (sp_C_6_B_bd 3 _).1) m, lane_sliceL_lt (fun k _ => (sp_C_6_B_bd 3 _).2) m⟩) t
    have heq : (laneInt 80 (zone_C_12_bs.getD 3 (0, 0)).1 (zone_C_12_bs.getD 3 (0, 0)).2 t : ℝ) = (([(sliceL 80 3072 256 sp_C_2_Bp_3, sliceL 80 3072 256 sp_C_2_Bm_3), (sliceL 80 3072 256 sp_C_3_Bp_3, sliceL 80 3072 256 sp_C_3_Bm_3), (sliceL 80 3072 256 sp_C_4_Bp_3, sliceL 80 3072 256 sp_C_4_Bm_3), (sliceL 80 3072 256 sp_C_5_Bp_3, sliceL 80 3072 256 sp_C_5_Bm_3), (sliceL 80 3072 256 sp_C_6_Bp_3, sliceL 80 3072 256 sp_C_6_Bm_3)].map fun pm => laneInt 80 pm.1 pm.2 t).sum : ℝ) := by change (laneInt 80 z_C_12_bp_3 z_C_12_bm_3 t : ℝ) = _; rw [z_C_12_bp_3_eq, z_C_12_bm_3_eq]; exact_mod_cast hsl
    rw [heq]; simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, Int.cast_add, laneInt_sliceL 80 3072 256 _ _ t _ht, show 3072 + t = j - 2048 by omega, sp_C_2_BpFn, sp_C_2_BmFn, sp_C_3_BpFn, sp_C_3_BmFn, sp_C_4_BpFn, sp_C_4_BmFn, sp_C_5_BpFn, sp_C_5_BmFn, sp_C_6_BpFn, sp_C_6_BmFn]; norm_num; ring
  | 4 =>
    have hsl := sum_list_laneInt (W := 80) (B := 74) (by omega) [(sliceL 80 3072 256 sp_C_2_Bp_4, sliceL 80 3072 256 sp_C_2_Bm_4), (sliceL 80 3072 256 sp_C_3_Bp_4, sliceL 80 3072 256 sp_C_3_Bm_4), (sliceL 80 3072 256 sp_C_4_Bp_4, sliceL 80 3072 256 sp_C_4_Bm_4), (sliceL 80 3072 256 sp_C_5_Bp_4, sliceL 80 3072 256 sp_C_5_Bm_4), (sliceL 80 3072 256 sp_C_6_Bp_4, sliceL 80 3072 256 sp_C_6_Bm_4)] (by norm_num) (fun pm hpm => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hpm
      rcases hpm with rfl | rfl | rfl | rfl | rfl
      · exact fun m => ⟨lane_sliceL_lt (fun k _ => (sp_C_2_B_bd 4 _).1) m, lane_sliceL_lt (fun k _ => (sp_C_2_B_bd 4 _).2) m⟩
      · exact fun m => ⟨lane_sliceL_lt (fun k _ => (sp_C_3_B_bd 4 _).1) m, lane_sliceL_lt (fun k _ => (sp_C_3_B_bd 4 _).2) m⟩
      · exact fun m => ⟨lane_sliceL_lt (fun k _ => (sp_C_4_B_bd 4 _).1) m, lane_sliceL_lt (fun k _ => (sp_C_4_B_bd 4 _).2) m⟩
      · exact fun m => ⟨lane_sliceL_lt (fun k _ => (sp_C_5_B_bd 4 _).1) m, lane_sliceL_lt (fun k _ => (sp_C_5_B_bd 4 _).2) m⟩
      · exact fun m => ⟨lane_sliceL_lt (fun k _ => (sp_C_6_B_bd 4 _).1) m, lane_sliceL_lt (fun k _ => (sp_C_6_B_bd 4 _).2) m⟩) t
    have heq : (laneInt 80 (zone_C_12_bs.getD 4 (0, 0)).1 (zone_C_12_bs.getD 4 (0, 0)).2 t : ℝ) = (([(sliceL 80 3072 256 sp_C_2_Bp_4, sliceL 80 3072 256 sp_C_2_Bm_4), (sliceL 80 3072 256 sp_C_3_Bp_4, sliceL 80 3072 256 sp_C_3_Bm_4), (sliceL 80 3072 256 sp_C_4_Bp_4, sliceL 80 3072 256 sp_C_4_Bm_4), (sliceL 80 3072 256 sp_C_5_Bp_4, sliceL 80 3072 256 sp_C_5_Bm_4), (sliceL 80 3072 256 sp_C_6_Bp_4, sliceL 80 3072 256 sp_C_6_Bm_4)].map fun pm => laneInt 80 pm.1 pm.2 t).sum : ℝ) := by change (laneInt 80 z_C_12_bp_4 z_C_12_bm_4 t : ℝ) = _; rw [z_C_12_bp_4_eq, z_C_12_bm_4_eq]; exact_mod_cast hsl
    rw [heq]; simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, Int.cast_add, laneInt_sliceL 80 3072 256 _ _ t _ht, show 3072 + t = j - 2048 by omega, sp_C_2_BpFn, sp_C_2_BmFn, sp_C_3_BpFn, sp_C_3_BmFn, sp_C_4_BpFn, sp_C_4_BmFn, sp_C_5_BpFn, sp_C_5_BmFn, sp_C_6_BpFn, sp_C_6_BmFn]; norm_num; ring
  | 5 =>
    have hsl := sum_list_laneInt (W := 80) (B := 74) (by omega) [(sliceL 80 3072 256 sp_C_2_Bp_5, sliceL 80 3072 256 sp_C_2_Bm_5), (sliceL 80 3072 256 sp_C_3_Bp_5, sliceL 80 3072 256 sp_C_3_Bm_5), (sliceL 80 3072 256 sp_C_4_Bp_5, sliceL 80 3072 256 sp_C_4_Bm_5), (sliceL 80 3072 256 sp_C_5_Bp_5, sliceL 80 3072 256 sp_C_5_Bm_5), (sliceL 80 3072 256 sp_C_6_Bp_5, sliceL 80 3072 256 sp_C_6_Bm_5)] (by norm_num) (fun pm hpm => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hpm
      rcases hpm with rfl | rfl | rfl | rfl | rfl
      · exact fun m => ⟨lane_sliceL_lt (fun k _ => (sp_C_2_B_bd 5 _).1) m, lane_sliceL_lt (fun k _ => (sp_C_2_B_bd 5 _).2) m⟩
      · exact fun m => ⟨lane_sliceL_lt (fun k _ => (sp_C_3_B_bd 5 _).1) m, lane_sliceL_lt (fun k _ => (sp_C_3_B_bd 5 _).2) m⟩
      · exact fun m => ⟨lane_sliceL_lt (fun k _ => (sp_C_4_B_bd 5 _).1) m, lane_sliceL_lt (fun k _ => (sp_C_4_B_bd 5 _).2) m⟩
      · exact fun m => ⟨lane_sliceL_lt (fun k _ => (sp_C_5_B_bd 5 _).1) m, lane_sliceL_lt (fun k _ => (sp_C_5_B_bd 5 _).2) m⟩
      · exact fun m => ⟨lane_sliceL_lt (fun k _ => (sp_C_6_B_bd 5 _).1) m, lane_sliceL_lt (fun k _ => (sp_C_6_B_bd 5 _).2) m⟩) t
    have heq : (laneInt 80 (zone_C_12_bs.getD 5 (0, 0)).1 (zone_C_12_bs.getD 5 (0, 0)).2 t : ℝ) = (([(sliceL 80 3072 256 sp_C_2_Bp_5, sliceL 80 3072 256 sp_C_2_Bm_5), (sliceL 80 3072 256 sp_C_3_Bp_5, sliceL 80 3072 256 sp_C_3_Bm_5), (sliceL 80 3072 256 sp_C_4_Bp_5, sliceL 80 3072 256 sp_C_4_Bm_5), (sliceL 80 3072 256 sp_C_5_Bp_5, sliceL 80 3072 256 sp_C_5_Bm_5), (sliceL 80 3072 256 sp_C_6_Bp_5, sliceL 80 3072 256 sp_C_6_Bm_5)].map fun pm => laneInt 80 pm.1 pm.2 t).sum : ℝ) := by change (laneInt 80 z_C_12_bp_5 z_C_12_bm_5 t : ℝ) = _; rw [z_C_12_bp_5_eq, z_C_12_bm_5_eq]; exact_mod_cast hsl
    rw [heq]; simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, Int.cast_add, laneInt_sliceL 80 3072 256 _ _ t _ht, show 3072 + t = j - 2048 by omega, sp_C_2_BpFn, sp_C_2_BmFn, sp_C_3_BpFn, sp_C_3_BmFn, sp_C_4_BpFn, sp_C_4_BmFn, sp_C_5_BpFn, sp_C_5_BmFn, sp_C_6_BpFn, sp_C_6_BmFn]; norm_num; ring
  | 6 =>
    have hsl := sum_list_laneInt (W := 80) (B := 74) (by omega) [(sliceL 80 3072 256 sp_C_2_Bp_6, sliceL 80 3072 256 sp_C_2_Bm_6), (sliceL 80 3072 256 sp_C_3_Bp_6, sliceL 80 3072 256 sp_C_3_Bm_6), (sliceL 80 3072 256 sp_C_4_Bp_6, sliceL 80 3072 256 sp_C_4_Bm_6), (sliceL 80 3072 256 sp_C_5_Bp_6, sliceL 80 3072 256 sp_C_5_Bm_6), (sliceL 80 3072 256 sp_C_6_Bp_6, sliceL 80 3072 256 sp_C_6_Bm_6)] (by norm_num) (fun pm hpm => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hpm
      rcases hpm with rfl | rfl | rfl | rfl | rfl
      · exact fun m => ⟨lane_sliceL_lt (fun k _ => (sp_C_2_B_bd 6 _).1) m, lane_sliceL_lt (fun k _ => (sp_C_2_B_bd 6 _).2) m⟩
      · exact fun m => ⟨lane_sliceL_lt (fun k _ => (sp_C_3_B_bd 6 _).1) m, lane_sliceL_lt (fun k _ => (sp_C_3_B_bd 6 _).2) m⟩
      · exact fun m => ⟨lane_sliceL_lt (fun k _ => (sp_C_4_B_bd 6 _).1) m, lane_sliceL_lt (fun k _ => (sp_C_4_B_bd 6 _).2) m⟩
      · exact fun m => ⟨lane_sliceL_lt (fun k _ => (sp_C_5_B_bd 6 _).1) m, lane_sliceL_lt (fun k _ => (sp_C_5_B_bd 6 _).2) m⟩
      · exact fun m => ⟨lane_sliceL_lt (fun k _ => (sp_C_6_B_bd 6 _).1) m, lane_sliceL_lt (fun k _ => (sp_C_6_B_bd 6 _).2) m⟩) t
    have heq : (laneInt 80 (zone_C_12_bs.getD 6 (0, 0)).1 (zone_C_12_bs.getD 6 (0, 0)).2 t : ℝ) = (([(sliceL 80 3072 256 sp_C_2_Bp_6, sliceL 80 3072 256 sp_C_2_Bm_6), (sliceL 80 3072 256 sp_C_3_Bp_6, sliceL 80 3072 256 sp_C_3_Bm_6), (sliceL 80 3072 256 sp_C_4_Bp_6, sliceL 80 3072 256 sp_C_4_Bm_6), (sliceL 80 3072 256 sp_C_5_Bp_6, sliceL 80 3072 256 sp_C_5_Bm_6), (sliceL 80 3072 256 sp_C_6_Bp_6, sliceL 80 3072 256 sp_C_6_Bm_6)].map fun pm => laneInt 80 pm.1 pm.2 t).sum : ℝ) := by change (laneInt 80 z_C_12_bp_6 z_C_12_bm_6 t : ℝ) = _; rw [z_C_12_bp_6_eq, z_C_12_bm_6_eq]; exact_mod_cast hsl
    rw [heq]; simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, Int.cast_add, laneInt_sliceL 80 3072 256 _ _ t _ht, show 3072 + t = j - 2048 by omega, sp_C_2_BpFn, sp_C_2_BmFn, sp_C_3_BpFn, sp_C_3_BmFn, sp_C_4_BpFn, sp_C_4_BmFn, sp_C_5_BpFn, sp_C_5_BmFn, sp_C_6_BpFn, sp_C_6_BmFn]; norm_num; ring
  | 7 =>
    have hsl := sum_list_laneInt (W := 80) (B := 74) (by omega) [(sliceL 80 3072 256 sp_C_2_Bp_7, sliceL 80 3072 256 sp_C_2_Bm_7), (sliceL 80 3072 256 sp_C_3_Bp_7, sliceL 80 3072 256 sp_C_3_Bm_7), (sliceL 80 3072 256 sp_C_4_Bp_7, sliceL 80 3072 256 sp_C_4_Bm_7), (sliceL 80 3072 256 sp_C_5_Bp_7, sliceL 80 3072 256 sp_C_5_Bm_7), (sliceL 80 3072 256 sp_C_6_Bp_7, sliceL 80 3072 256 sp_C_6_Bm_7)] (by norm_num) (fun pm hpm => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hpm
      rcases hpm with rfl | rfl | rfl | rfl | rfl
      · exact fun m => ⟨lane_sliceL_lt (fun k _ => (sp_C_2_B_bd 7 _).1) m, lane_sliceL_lt (fun k _ => (sp_C_2_B_bd 7 _).2) m⟩
      · exact fun m => ⟨lane_sliceL_lt (fun k _ => (sp_C_3_B_bd 7 _).1) m, lane_sliceL_lt (fun k _ => (sp_C_3_B_bd 7 _).2) m⟩
      · exact fun m => ⟨lane_sliceL_lt (fun k _ => (sp_C_4_B_bd 7 _).1) m, lane_sliceL_lt (fun k _ => (sp_C_4_B_bd 7 _).2) m⟩
      · exact fun m => ⟨lane_sliceL_lt (fun k _ => (sp_C_5_B_bd 7 _).1) m, lane_sliceL_lt (fun k _ => (sp_C_5_B_bd 7 _).2) m⟩
      · exact fun m => ⟨lane_sliceL_lt (fun k _ => (sp_C_6_B_bd 7 _).1) m, lane_sliceL_lt (fun k _ => (sp_C_6_B_bd 7 _).2) m⟩) t
    have heq : (laneInt 80 (zone_C_12_bs.getD 7 (0, 0)).1 (zone_C_12_bs.getD 7 (0, 0)).2 t : ℝ) = (([(sliceL 80 3072 256 sp_C_2_Bp_7, sliceL 80 3072 256 sp_C_2_Bm_7), (sliceL 80 3072 256 sp_C_3_Bp_7, sliceL 80 3072 256 sp_C_3_Bm_7), (sliceL 80 3072 256 sp_C_4_Bp_7, sliceL 80 3072 256 sp_C_4_Bm_7), (sliceL 80 3072 256 sp_C_5_Bp_7, sliceL 80 3072 256 sp_C_5_Bm_7), (sliceL 80 3072 256 sp_C_6_Bp_7, sliceL 80 3072 256 sp_C_6_Bm_7)].map fun pm => laneInt 80 pm.1 pm.2 t).sum : ℝ) := by change (laneInt 80 z_C_12_bp_7 z_C_12_bm_7 t : ℝ) = _; rw [z_C_12_bp_7_eq, z_C_12_bm_7_eq]; exact_mod_cast hsl
    rw [heq]; simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, Int.cast_add, laneInt_sliceL 80 3072 256 _ _ t _ht, show 3072 + t = j - 2048 by omega, sp_C_2_BpFn, sp_C_2_BmFn, sp_C_3_BpFn, sp_C_3_BmFn, sp_C_4_BpFn, sp_C_4_BmFn, sp_C_5_BpFn, sp_C_5_BmFn, sp_C_6_BpFn, sp_C_6_BmFn]; norm_num; ring
  | 8 =>
    have hsl := sum_list_laneInt (W := 80) (B := 74) (by omega) [(sliceL 80 3072 256 sp_C_2_Bp_8, sliceL 80 3072 256 sp_C_2_Bm_8), (sliceL 80 3072 256 sp_C_3_Bp_8, sliceL 80 3072 256 sp_C_3_Bm_8), (sliceL 80 3072 256 sp_C_4_Bp_8, sliceL 80 3072 256 sp_C_4_Bm_8), (sliceL 80 3072 256 sp_C_5_Bp_8, sliceL 80 3072 256 sp_C_5_Bm_8), (sliceL 80 3072 256 sp_C_6_Bp_8, sliceL 80 3072 256 sp_C_6_Bm_8)] (by norm_num) (fun pm hpm => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hpm
      rcases hpm with rfl | rfl | rfl | rfl | rfl
      · exact fun m => ⟨lane_sliceL_lt (fun k _ => (sp_C_2_B_bd 8 _).1) m, lane_sliceL_lt (fun k _ => (sp_C_2_B_bd 8 _).2) m⟩
      · exact fun m => ⟨lane_sliceL_lt (fun k _ => (sp_C_3_B_bd 8 _).1) m, lane_sliceL_lt (fun k _ => (sp_C_3_B_bd 8 _).2) m⟩
      · exact fun m => ⟨lane_sliceL_lt (fun k _ => (sp_C_4_B_bd 8 _).1) m, lane_sliceL_lt (fun k _ => (sp_C_4_B_bd 8 _).2) m⟩
      · exact fun m => ⟨lane_sliceL_lt (fun k _ => (sp_C_5_B_bd 8 _).1) m, lane_sliceL_lt (fun k _ => (sp_C_5_B_bd 8 _).2) m⟩
      · exact fun m => ⟨lane_sliceL_lt (fun k _ => (sp_C_6_B_bd 8 _).1) m, lane_sliceL_lt (fun k _ => (sp_C_6_B_bd 8 _).2) m⟩) t
    have heq : (laneInt 80 (zone_C_12_bs.getD 8 (0, 0)).1 (zone_C_12_bs.getD 8 (0, 0)).2 t : ℝ) = (([(sliceL 80 3072 256 sp_C_2_Bp_8, sliceL 80 3072 256 sp_C_2_Bm_8), (sliceL 80 3072 256 sp_C_3_Bp_8, sliceL 80 3072 256 sp_C_3_Bm_8), (sliceL 80 3072 256 sp_C_4_Bp_8, sliceL 80 3072 256 sp_C_4_Bm_8), (sliceL 80 3072 256 sp_C_5_Bp_8, sliceL 80 3072 256 sp_C_5_Bm_8), (sliceL 80 3072 256 sp_C_6_Bp_8, sliceL 80 3072 256 sp_C_6_Bm_8)].map fun pm => laneInt 80 pm.1 pm.2 t).sum : ℝ) := by change (laneInt 80 z_C_12_bp_8 z_C_12_bm_8 t : ℝ) = _; rw [z_C_12_bp_8_eq, z_C_12_bm_8_eq]; exact_mod_cast hsl
    rw [heq]; simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, Int.cast_add, laneInt_sliceL 80 3072 256 _ _ t _ht, show 3072 + t = j - 2048 by omega, sp_C_2_BpFn, sp_C_2_BmFn, sp_C_3_BpFn, sp_C_3_BmFn, sp_C_4_BpFn, sp_C_4_BmFn, sp_C_5_BpFn, sp_C_5_BmFn, sp_C_6_BpFn, sp_C_6_BmFn]; norm_num; ring
  | 9 =>
    have hsl := sum_list_laneInt (W := 80) (B := 74) (by omega) [(sliceL 80 3072 256 sp_C_2_Bp_9, sliceL 80 3072 256 sp_C_2_Bm_9), (sliceL 80 3072 256 sp_C_3_Bp_9, sliceL 80 3072 256 sp_C_3_Bm_9), (sliceL 80 3072 256 sp_C_4_Bp_9, sliceL 80 3072 256 sp_C_4_Bm_9), (sliceL 80 3072 256 sp_C_5_Bp_9, sliceL 80 3072 256 sp_C_5_Bm_9), (sliceL 80 3072 256 sp_C_6_Bp_9, sliceL 80 3072 256 sp_C_6_Bm_9)] (by norm_num) (fun pm hpm => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hpm
      rcases hpm with rfl | rfl | rfl | rfl | rfl
      · exact fun m => ⟨lane_sliceL_lt (fun k _ => (sp_C_2_B_bd 9 _).1) m, lane_sliceL_lt (fun k _ => (sp_C_2_B_bd 9 _).2) m⟩
      · exact fun m => ⟨lane_sliceL_lt (fun k _ => (sp_C_3_B_bd 9 _).1) m, lane_sliceL_lt (fun k _ => (sp_C_3_B_bd 9 _).2) m⟩
      · exact fun m => ⟨lane_sliceL_lt (fun k _ => (sp_C_4_B_bd 9 _).1) m, lane_sliceL_lt (fun k _ => (sp_C_4_B_bd 9 _).2) m⟩
      · exact fun m => ⟨lane_sliceL_lt (fun k _ => (sp_C_5_B_bd 9 _).1) m, lane_sliceL_lt (fun k _ => (sp_C_5_B_bd 9 _).2) m⟩
      · exact fun m => ⟨lane_sliceL_lt (fun k _ => (sp_C_6_B_bd 9 _).1) m, lane_sliceL_lt (fun k _ => (sp_C_6_B_bd 9 _).2) m⟩) t
    have heq : (laneInt 80 (zone_C_12_bs.getD 9 (0, 0)).1 (zone_C_12_bs.getD 9 (0, 0)).2 t : ℝ) = (([(sliceL 80 3072 256 sp_C_2_Bp_9, sliceL 80 3072 256 sp_C_2_Bm_9), (sliceL 80 3072 256 sp_C_3_Bp_9, sliceL 80 3072 256 sp_C_3_Bm_9), (sliceL 80 3072 256 sp_C_4_Bp_9, sliceL 80 3072 256 sp_C_4_Bm_9), (sliceL 80 3072 256 sp_C_5_Bp_9, sliceL 80 3072 256 sp_C_5_Bm_9), (sliceL 80 3072 256 sp_C_6_Bp_9, sliceL 80 3072 256 sp_C_6_Bm_9)].map fun pm => laneInt 80 pm.1 pm.2 t).sum : ℝ) := by change (laneInt 80 z_C_12_bp_9 z_C_12_bm_9 t : ℝ) = _; rw [z_C_12_bp_9_eq, z_C_12_bm_9_eq]; exact_mod_cast hsl
    rw [heq]; simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, Int.cast_add, laneInt_sliceL 80 3072 256 _ _ t _ht, show 3072 + t = j - 2048 by omega, sp_C_2_BpFn, sp_C_2_BmFn, sp_C_3_BpFn, sp_C_3_BmFn, sp_C_4_BpFn, sp_C_4_BmFn, sp_C_5_BpFn, sp_C_5_BmFn, sp_C_6_BpFn, sp_C_6_BmFn]; norm_num; ring
  | 10 =>
    have hsl := sum_list_laneInt (W := 80) (B := 74) (by omega) [(sliceL 80 3072 256 sp_C_3_Bp_10, sliceL 80 3072 256 sp_C_3_Bm_10), (sliceL 80 3072 256 sp_C_4_Bp_10, sliceL 80 3072 256 sp_C_4_Bm_10), (sliceL 80 3072 256 sp_C_5_Bp_10, sliceL 80 3072 256 sp_C_5_Bm_10), (sliceL 80 3072 256 sp_C_6_Bp_10, sliceL 80 3072 256 sp_C_6_Bm_10)] (by norm_num) (fun pm hpm => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hpm
      rcases hpm with rfl | rfl | rfl | rfl
      · exact fun m => ⟨lane_sliceL_lt (fun k _ => (sp_C_3_B_bd 10 _).1) m, lane_sliceL_lt (fun k _ => (sp_C_3_B_bd 10 _).2) m⟩
      · exact fun m => ⟨lane_sliceL_lt (fun k _ => (sp_C_4_B_bd 10 _).1) m, lane_sliceL_lt (fun k _ => (sp_C_4_B_bd 10 _).2) m⟩
      · exact fun m => ⟨lane_sliceL_lt (fun k _ => (sp_C_5_B_bd 10 _).1) m, lane_sliceL_lt (fun k _ => (sp_C_5_B_bd 10 _).2) m⟩
      · exact fun m => ⟨lane_sliceL_lt (fun k _ => (sp_C_6_B_bd 10 _).1) m, lane_sliceL_lt (fun k _ => (sp_C_6_B_bd 10 _).2) m⟩) t
    have heq : (laneInt 80 (zone_C_12_bs.getD 10 (0, 0)).1 (zone_C_12_bs.getD 10 (0, 0)).2 t : ℝ) = (([(sliceL 80 3072 256 sp_C_3_Bp_10, sliceL 80 3072 256 sp_C_3_Bm_10), (sliceL 80 3072 256 sp_C_4_Bp_10, sliceL 80 3072 256 sp_C_4_Bm_10), (sliceL 80 3072 256 sp_C_5_Bp_10, sliceL 80 3072 256 sp_C_5_Bm_10), (sliceL 80 3072 256 sp_C_6_Bp_10, sliceL 80 3072 256 sp_C_6_Bm_10)].map fun pm => laneInt 80 pm.1 pm.2 t).sum : ℝ) := by change (laneInt 80 z_C_12_bp_10 z_C_12_bm_10 t : ℝ) = _; rw [z_C_12_bp_10_eq, z_C_12_bm_10_eq]; exact_mod_cast hsl
    rw [heq]; simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, Int.cast_add, laneInt_sliceL 80 3072 256 _ _ t _ht, show 3072 + t = j - 2048 by omega, sp_C_3_BpFn, sp_C_3_BmFn, sp_C_4_BpFn, sp_C_4_BmFn, sp_C_5_BpFn, sp_C_5_BmFn, sp_C_6_BpFn, sp_C_6_BmFn]; norm_num; ring
  | 11 =>
    have hsl := sum_list_laneInt (W := 80) (B := 74) (by omega) [(sliceL 80 3072 256 sp_C_3_Bp_11, sliceL 80 3072 256 sp_C_3_Bm_11), (sliceL 80 3072 256 sp_C_4_Bp_11, sliceL 80 3072 256 sp_C_4_Bm_11), (sliceL 80 3072 256 sp_C_5_Bp_11, sliceL 80 3072 256 sp_C_5_Bm_11), (sliceL 80 3072 256 sp_C_6_Bp_11, sliceL 80 3072 256 sp_C_6_Bm_11)] (by norm_num) (fun pm hpm => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hpm
      rcases hpm with rfl | rfl | rfl | rfl
      · exact fun m => ⟨lane_sliceL_lt (fun k _ => (sp_C_3_B_bd 11 _).1) m, lane_sliceL_lt (fun k _ => (sp_C_3_B_bd 11 _).2) m⟩
      · exact fun m => ⟨lane_sliceL_lt (fun k _ => (sp_C_4_B_bd 11 _).1) m, lane_sliceL_lt (fun k _ => (sp_C_4_B_bd 11 _).2) m⟩
      · exact fun m => ⟨lane_sliceL_lt (fun k _ => (sp_C_5_B_bd 11 _).1) m, lane_sliceL_lt (fun k _ => (sp_C_5_B_bd 11 _).2) m⟩
      · exact fun m => ⟨lane_sliceL_lt (fun k _ => (sp_C_6_B_bd 11 _).1) m, lane_sliceL_lt (fun k _ => (sp_C_6_B_bd 11 _).2) m⟩) t
    have heq : (laneInt 80 (zone_C_12_bs.getD 11 (0, 0)).1 (zone_C_12_bs.getD 11 (0, 0)).2 t : ℝ) = (([(sliceL 80 3072 256 sp_C_3_Bp_11, sliceL 80 3072 256 sp_C_3_Bm_11), (sliceL 80 3072 256 sp_C_4_Bp_11, sliceL 80 3072 256 sp_C_4_Bm_11), (sliceL 80 3072 256 sp_C_5_Bp_11, sliceL 80 3072 256 sp_C_5_Bm_11), (sliceL 80 3072 256 sp_C_6_Bp_11, sliceL 80 3072 256 sp_C_6_Bm_11)].map fun pm => laneInt 80 pm.1 pm.2 t).sum : ℝ) := by change (laneInt 80 z_C_12_bp_11 z_C_12_bm_11 t : ℝ) = _; rw [z_C_12_bp_11_eq, z_C_12_bm_11_eq]; exact_mod_cast hsl
    rw [heq]; simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, Int.cast_add, laneInt_sliceL 80 3072 256 _ _ t _ht, show 3072 + t = j - 2048 by omega, sp_C_3_BpFn, sp_C_3_BmFn, sp_C_4_BpFn, sp_C_4_BmFn, sp_C_5_BpFn, sp_C_5_BmFn, sp_C_6_BpFn, sp_C_6_BmFn]; norm_num; ring
  | 12 =>
    have hsl := sum_list_laneInt (W := 80) (B := 74) (by omega) [(sliceL 80 3072 256 sp_C_4_Bp_12, sliceL 80 3072 256 sp_C_4_Bm_12), (sliceL 80 3072 256 sp_C_5_Bp_12, sliceL 80 3072 256 sp_C_5_Bm_12), (sliceL 80 3072 256 sp_C_6_Bp_12, sliceL 80 3072 256 sp_C_6_Bm_12)] (by norm_num) (fun pm hpm => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hpm
      rcases hpm with rfl | rfl | rfl
      · exact fun m => ⟨lane_sliceL_lt (fun k _ => (sp_C_4_B_bd 12 _).1) m, lane_sliceL_lt (fun k _ => (sp_C_4_B_bd 12 _).2) m⟩
      · exact fun m => ⟨lane_sliceL_lt (fun k _ => (sp_C_5_B_bd 12 _).1) m, lane_sliceL_lt (fun k _ => (sp_C_5_B_bd 12 _).2) m⟩
      · exact fun m => ⟨lane_sliceL_lt (fun k _ => (sp_C_6_B_bd 12 _).1) m, lane_sliceL_lt (fun k _ => (sp_C_6_B_bd 12 _).2) m⟩) t
    have heq : (laneInt 80 (zone_C_12_bs.getD 12 (0, 0)).1 (zone_C_12_bs.getD 12 (0, 0)).2 t : ℝ) = (([(sliceL 80 3072 256 sp_C_4_Bp_12, sliceL 80 3072 256 sp_C_4_Bm_12), (sliceL 80 3072 256 sp_C_5_Bp_12, sliceL 80 3072 256 sp_C_5_Bm_12), (sliceL 80 3072 256 sp_C_6_Bp_12, sliceL 80 3072 256 sp_C_6_Bm_12)].map fun pm => laneInt 80 pm.1 pm.2 t).sum : ℝ) := by change (laneInt 80 z_C_12_bp_12 z_C_12_bm_12 t : ℝ) = _; rw [z_C_12_bp_12_eq, z_C_12_bm_12_eq]; exact_mod_cast hsl
    rw [heq]; simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, Int.cast_add, laneInt_sliceL 80 3072 256 _ _ t _ht, show 3072 + t = j - 2048 by omega, sp_C_4_BpFn, sp_C_4_BmFn, sp_C_5_BpFn, sp_C_5_BmFn, sp_C_6_BpFn, sp_C_6_BmFn]; norm_num; ring
  | 13 =>
    have hsl := sum_list_laneInt (W := 80) (B := 74) (by omega) [(sliceL 80 3072 256 sp_C_5_Bp_13, sliceL 80 3072 256 sp_C_5_Bm_13), (sliceL 80 3072 256 sp_C_6_Bp_13, sliceL 80 3072 256 sp_C_6_Bm_13)] (by norm_num) (fun pm hpm => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hpm
      rcases hpm with rfl | rfl
      · exact fun m => ⟨lane_sliceL_lt (fun k _ => (sp_C_5_B_bd 13 _).1) m, lane_sliceL_lt (fun k _ => (sp_C_5_B_bd 13 _).2) m⟩
      · exact fun m => ⟨lane_sliceL_lt (fun k _ => (sp_C_6_B_bd 13 _).1) m, lane_sliceL_lt (fun k _ => (sp_C_6_B_bd 13 _).2) m⟩) t
    have heq : (laneInt 80 (zone_C_12_bs.getD 13 (0, 0)).1 (zone_C_12_bs.getD 13 (0, 0)).2 t : ℝ) = (([(sliceL 80 3072 256 sp_C_5_Bp_13, sliceL 80 3072 256 sp_C_5_Bm_13), (sliceL 80 3072 256 sp_C_6_Bp_13, sliceL 80 3072 256 sp_C_6_Bm_13)].map fun pm => laneInt 80 pm.1 pm.2 t).sum : ℝ) := by change (laneInt 80 z_C_12_bp_13 z_C_12_bm_13 t : ℝ) = _; rw [z_C_12_bp_13_eq, z_C_12_bm_13_eq]; exact_mod_cast hsl
    rw [heq]; simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, Int.cast_add, laneInt_sliceL 80 3072 256 _ _ t _ht, show 3072 + t = j - 2048 by omega, sp_C_5_BpFn, sp_C_5_BmFn, sp_C_6_BpFn, sp_C_6_BmFn]; norm_num
  | 14 =>
    have hsl := sum_list_laneInt (W := 80) (B := 74) (by omega) [(sliceL 80 3072 256 sp_C_5_Bp_14, sliceL 80 3072 256 sp_C_5_Bm_14), (sliceL 80 3072 256 sp_C_6_Bp_14, sliceL 80 3072 256 sp_C_6_Bm_14)] (by norm_num) (fun pm hpm => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hpm
      rcases hpm with rfl | rfl
      · exact fun m => ⟨lane_sliceL_lt (fun k _ => (sp_C_5_B_bd 14 _).1) m, lane_sliceL_lt (fun k _ => (sp_C_5_B_bd 14 _).2) m⟩
      · exact fun m => ⟨lane_sliceL_lt (fun k _ => (sp_C_6_B_bd 14 _).1) m, lane_sliceL_lt (fun k _ => (sp_C_6_B_bd 14 _).2) m⟩) t
    have heq : (laneInt 80 (zone_C_12_bs.getD 14 (0, 0)).1 (zone_C_12_bs.getD 14 (0, 0)).2 t : ℝ) = (([(sliceL 80 3072 256 sp_C_5_Bp_14, sliceL 80 3072 256 sp_C_5_Bm_14), (sliceL 80 3072 256 sp_C_6_Bp_14, sliceL 80 3072 256 sp_C_6_Bm_14)].map fun pm => laneInt 80 pm.1 pm.2 t).sum : ℝ) := by change (laneInt 80 z_C_12_bp_14 z_C_12_bm_14 t : ℝ) = _; rw [z_C_12_bp_14_eq, z_C_12_bm_14_eq]; exact_mod_cast hsl
    rw [heq]; simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, Int.cast_add, laneInt_sliceL 80 3072 256 _ _ t _ht, show 3072 + t = j - 2048 by omega, sp_C_5_BpFn, sp_C_5_BmFn, sp_C_6_BpFn, sp_C_6_BmFn]; norm_num
  | _ + 15 => omega

lemma shard_C_12 : ∀ y : ℝ, (2 * (5120 : ℝ) - 1) / (2 * 32) ≤ y → y ≤ (2 * (5376 : ℝ) - 1) / (2 * 32) → 0 < gsum allTriples y := by
  refine grid_cover_pos (Q := 32) (j0 := 5120) (j1 := 5376) (by omega) (by omega) fun j hj1 hj2 u hu => ?_
  set t := j - 5120 with ht_def
  have ht : t < 256 := by omega
  push_cast
  set y := (j : ℝ) / 32 + u / (2 * 32) with hy_def
  have hy_ge : (2 * (5120 : ℝ) - 1) / (2 * 32) ≤ y := by (have hjR : (5120 : ℝ) ≤ j := by exact_mod_cast hj1); rw [abs_le] at hu; dsimp [y]; linarith only [hjR, hu.1]
  have hck := checkZoneShard_sound 80 3044684630023864376012322848952 8 256 zone_C_12_bs _ zone_C_12_fs zone_C_12_ok t ht hu
  have hsum_sp := shard_C_12_sp hj1 ht ht_def
  have hlen_bs : zone_C_12_bs.length = 14 + 1 := rfl
  push_cast at hck
  simp only [hlen_bs, List.map_map, Function.comp_def, Int.cast_sum, Int.cast_mul, apply_ite Int.cast, Int.cast_zero, show (18446744073709551616 : ℝ) = 2 ^ 64 by norm_num] at hck
  rw [zone_poly_split 14 (fun i => (laneInt 80 (zone_C_12_bs.getD i (0, 0)).1 (zone_C_12_bs.getD i (0, 0)).2 t : ℝ)) _ zone_C_12_fs t u] at hck
  have hsp_rew : ∑ i ∈ range (14 + 1), (laneInt 80 (zone_C_12_bs.getD i (0, 0)).1 (zone_C_12_bs.getD i (0, 0)).2 t : ℝ) / 2 ^ 64 * u ^ i = (∑ p ∈ range (9 + 1), (laneInt 80 (sp_C_2_BpFn p) (sp_C_2_BmFn p) (j - 2048) : ℝ) / 2 ^ 64 * u ^ p) + (∑ p ∈ range (11 + 1), (laneInt 80 (sp_C_3_BpFn p) (sp_C_3_BmFn p) (j - 2048) : ℝ) / 2 ^ 64 * u ^ p) + (∑ p ∈ range (12 + 1), (laneInt 80 (sp_C_4_BpFn p) (sp_C_4_BmFn p) (j - 2048) : ℝ) / 2 ^ 64 * u ^ p) + (∑ p ∈ range (14 + 1), (laneInt 80 (sp_C_5_BpFn p) (sp_C_5_BmFn p) (j - 2048) : ℝ) / 2 ^ 64 * u ^ p) + (∑ p ∈ range (14 + 1), (laneInt 80 (sp_C_6_BpFn p) (sp_C_6_BmFn p) (j - 2048) : ℝ) / 2 ^ 64 * u ^ p) := by
    have h1 : ∀ i ∈ range (14 + 1), (laneInt 80 (zone_C_12_bs.getD i (0, 0)).1 (zone_C_12_bs.getD i (0, 0)).2 t : ℝ) / 2 ^ 64 * u ^ i = (if i < 10 then (laneInt 80 (sp_C_2_BpFn i) (sp_C_2_BmFn i) (j - 2048) : ℝ) / 2 ^ 64 * u ^ i else 0) + (if i < 12 then (laneInt 80 (sp_C_3_BpFn i) (sp_C_3_BmFn i) (j - 2048) : ℝ) / 2 ^ 64 * u ^ i else 0) + (if i < 13 then (laneInt 80 (sp_C_4_BpFn i) (sp_C_4_BmFn i) (j - 2048) : ℝ) / 2 ^ 64 * u ^ i else 0) + (if i < 15 then (laneInt 80 (sp_C_5_BpFn i) (sp_C_5_BmFn i) (j - 2048) : ℝ) / 2 ^ 64 * u ^ i else 0) + (if i < 15 then (laneInt 80 (sp_C_6_BpFn i) (sp_C_6_BmFn i) (j - 2048) : ℝ) / 2 ^ 64 * u ^ i else 0) := fun i hi => by rw [hsum_sp i (Finset.mem_range.mp hi)]; simp only [add_div, add_mul, ite_div, zero_div, ite_mul, zero_mul]
    rw [Finset.sum_congr rfl h1]; simp only [Finset.sum_add_distrib]
    rw [sum_range_ite_lt_C (14 + 1) (9 + 1) _ (by omega), sum_range_ite_lt_C (14 + 1) (11 + 1) _ (by omega), sum_range_ite_lt_C (14 + 1) (12 + 1) _ (by omega), sum_range_ite_lt_C (14 + 1) (14 + 1) _ (by omega), sum_range_ite_lt_C (14 + 1) (14 + 1) _ (by omega)]
  have hg_eq := allTriples_eq_C y
  have hcTf := cT_ft_abs_le (y := y) (by linarith only [hy_ge])
  rw [z_C_12_tf_eq] at hck
  have htf_l : (lane 80 (sliceL 80 0 256 tf_zoneC) t : ℝ) / 2 ^ 64 - ((5327 : ℝ) / 50000000000000000000) ≤ ((1082747501 : ℝ) / 140737488355328) * gb (1 / 1024) 220 y := by
    rw [lane_sliceL 80 0 256 tf_zoneC t ht, show 0 + t = j - 5120 by omega, tf_zoneC_lane j (by omega) (by omega)]
    rw [show y = (j : ℝ) / 32 + 1 / (2 * 32) * u by dsimp [y]; ring]
    exact tail_floor_lower (Q := 32) (j := j) (jT := 7040) (by norm_num) (by norm_num) (by omega) (by positivity) (by norm_num) hu (by norm_num) (tf_half_sound _ (by omega))
  have hsp0 := sp_om_C_0 (y := y) (by linarith only [hy_ge])
  have hft0 := ft_om_C_0 (y := y) (by linarith only [hy_ge])
  have hsp1 := sp_post_C_1 (y := y) (by linarith only [hy_ge])
  have hft1 := ft_om_C_1 (y := y) (by linarith only [hy_ge])
  have hsp2 := sp_C_2_sound (j := j) (by omega) (by omega) hu; rw [← hy_def] at hsp2
  have hft2 := ft_om_C_2 (y := y) (by linarith only [hy_ge])
  have hsp3 := sp_C_3_sound (j := j) (by omega) (by omega) hu; rw [← hy_def] at hsp3
  have hft3 := ft_om_C_3 (y := y) (by linarith only [hy_ge])
  have hsp4 := sp_C_4_sound (j := j) (by omega) (by omega) hu; rw [← hy_def] at hsp4
  have hft4 := ft_om_C_4 (y := y) (by linarith only [hy_ge])
  have hsp5 := sp_C_5_sound (j := j) (by omega) (by omega) hu; rw [← hy_def] at hsp5
  have hft5 := ft_om_C_5 (y := y) (by linarith only [hy_ge])
  have hsp6 := sp_C_6_sound (j := j) (by omega) (by omega) hu; rw [← hy_def] at hsp6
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
  simp only [zone_C_12_fs, List.map_nil, List.sum_nil, add_zero] at hck
  rw [hsp_rew] at hck
  linarith only [hck, hg_eq, htf_l, (abs_le.mp hcTf).1, (abs_le.mp hsp0).1, (abs_le.mp hft0).1, (abs_le.mp hsp1).1, (abs_le.mp hft1).1, (abs_le.mp hsp2).1, (abs_le.mp hft2).1, (abs_le.mp hsp3).1, (abs_le.mp hft3).1, (abs_le.mp hsp4).1, (abs_le.mp hft4).1, (abs_le.mp hsp5).1, (abs_le.mp hft5).1, (abs_le.mp hsp6).1, (abs_le.mp hft6).1, (abs_le.mp hsp7).1, (abs_le.mp hft7).1, (abs_le.mp hsp8).1, (abs_le.mp hft8).1, (abs_le.mp hsp9).1, (abs_le.mp hft9).1, (abs_le.mp hsp10).1, (abs_le.mp hft10).1, (abs_le.mp hsp11).1, (abs_le.mp hft11).1]

private lemma shard_C_13_sp {j t : ℕ} (_hj1 : 5376 ≤ j) (_ht : t < 256) (_ht_eq : t = j - 5376) :
    ∀ i < 15, (laneInt 80 (zone_C_13_bs.getD i (0, 0)).1 (zone_C_13_bs.getD i (0, 0)).2 t : ℝ) = (if i < 10 then (laneInt 80 (sp_C_2_BpFn i) (sp_C_2_BmFn i) (j - 2048) : ℝ) else 0) + (if i < 12 then (laneInt 80 (sp_C_3_BpFn i) (sp_C_3_BmFn i) (j - 2048) : ℝ) else 0) + (if i < 13 then (laneInt 80 (sp_C_4_BpFn i) (sp_C_4_BmFn i) (j - 2048) : ℝ) else 0) + (if i < 15 then (laneInt 80 (sp_C_5_BpFn i) (sp_C_5_BmFn i) (j - 2048) : ℝ) else 0) + (if i < 15 then (laneInt 80 (sp_C_6_BpFn i) (sp_C_6_BmFn i) (j - 2048) : ℝ) else 0) := by
  intro i hi; match i with
  | 0 =>
    have hsl := sum_list_laneInt (W := 80) (B := 74) (by omega) [(sliceL 80 3328 256 sp_C_2_Bp_0, sliceL 80 3328 256 sp_C_2_Bm_0), (sliceL 80 3328 256 sp_C_3_Bp_0, sliceL 80 3328 256 sp_C_3_Bm_0), (sliceL 80 3328 256 sp_C_4_Bp_0, sliceL 80 3328 256 sp_C_4_Bm_0), (sliceL 80 3328 256 sp_C_5_Bp_0, sliceL 80 3328 256 sp_C_5_Bm_0), (sliceL 80 3328 256 sp_C_6_Bp_0, sliceL 80 3328 256 sp_C_6_Bm_0)] (by norm_num) (fun pm hpm => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hpm
      rcases hpm with rfl | rfl | rfl | rfl | rfl
      · exact fun m => ⟨lane_sliceL_lt (fun k _ => (sp_C_2_B_bd 0 _).1) m, lane_sliceL_lt (fun k _ => (sp_C_2_B_bd 0 _).2) m⟩
      · exact fun m => ⟨lane_sliceL_lt (fun k _ => (sp_C_3_B_bd 0 _).1) m, lane_sliceL_lt (fun k _ => (sp_C_3_B_bd 0 _).2) m⟩
      · exact fun m => ⟨lane_sliceL_lt (fun k _ => (sp_C_4_B_bd 0 _).1) m, lane_sliceL_lt (fun k _ => (sp_C_4_B_bd 0 _).2) m⟩
      · exact fun m => ⟨lane_sliceL_lt (fun k _ => (sp_C_5_B_bd 0 _).1) m, lane_sliceL_lt (fun k _ => (sp_C_5_B_bd 0 _).2) m⟩
      · exact fun m => ⟨lane_sliceL_lt (fun k _ => (sp_C_6_B_bd 0 _).1) m, lane_sliceL_lt (fun k _ => (sp_C_6_B_bd 0 _).2) m⟩) t
    have heq : (laneInt 80 (zone_C_13_bs.getD 0 (0, 0)).1 (zone_C_13_bs.getD 0 (0, 0)).2 t : ℝ) = (([(sliceL 80 3328 256 sp_C_2_Bp_0, sliceL 80 3328 256 sp_C_2_Bm_0), (sliceL 80 3328 256 sp_C_3_Bp_0, sliceL 80 3328 256 sp_C_3_Bm_0), (sliceL 80 3328 256 sp_C_4_Bp_0, sliceL 80 3328 256 sp_C_4_Bm_0), (sliceL 80 3328 256 sp_C_5_Bp_0, sliceL 80 3328 256 sp_C_5_Bm_0), (sliceL 80 3328 256 sp_C_6_Bp_0, sliceL 80 3328 256 sp_C_6_Bm_0)].map fun pm => laneInt 80 pm.1 pm.2 t).sum : ℝ) := by change (laneInt 80 z_C_13_bp_0 z_C_13_bm_0 t : ℝ) = _; rw [z_C_13_bp_0_eq, z_C_13_bm_0_eq]; exact_mod_cast hsl
    rw [heq]; simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, Int.cast_add, laneInt_sliceL 80 3328 256 _ _ t _ht, show 3328 + t = j - 2048 by omega, sp_C_2_BpFn, sp_C_2_BmFn, sp_C_3_BpFn, sp_C_3_BmFn, sp_C_4_BpFn, sp_C_4_BmFn, sp_C_5_BpFn, sp_C_5_BmFn, sp_C_6_BpFn, sp_C_6_BmFn]; norm_num; ring
  | 1 =>
    have hsl := sum_list_laneInt (W := 80) (B := 74) (by omega) [(sliceL 80 3328 256 sp_C_2_Bp_1, sliceL 80 3328 256 sp_C_2_Bm_1), (sliceL 80 3328 256 sp_C_3_Bp_1, sliceL 80 3328 256 sp_C_3_Bm_1), (sliceL 80 3328 256 sp_C_4_Bp_1, sliceL 80 3328 256 sp_C_4_Bm_1), (sliceL 80 3328 256 sp_C_5_Bp_1, sliceL 80 3328 256 sp_C_5_Bm_1), (sliceL 80 3328 256 sp_C_6_Bp_1, sliceL 80 3328 256 sp_C_6_Bm_1)] (by norm_num) (fun pm hpm => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hpm
      rcases hpm with rfl | rfl | rfl | rfl | rfl
      · exact fun m => ⟨lane_sliceL_lt (fun k _ => (sp_C_2_B_bd 1 _).1) m, lane_sliceL_lt (fun k _ => (sp_C_2_B_bd 1 _).2) m⟩
      · exact fun m => ⟨lane_sliceL_lt (fun k _ => (sp_C_3_B_bd 1 _).1) m, lane_sliceL_lt (fun k _ => (sp_C_3_B_bd 1 _).2) m⟩
      · exact fun m => ⟨lane_sliceL_lt (fun k _ => (sp_C_4_B_bd 1 _).1) m, lane_sliceL_lt (fun k _ => (sp_C_4_B_bd 1 _).2) m⟩
      · exact fun m => ⟨lane_sliceL_lt (fun k _ => (sp_C_5_B_bd 1 _).1) m, lane_sliceL_lt (fun k _ => (sp_C_5_B_bd 1 _).2) m⟩
      · exact fun m => ⟨lane_sliceL_lt (fun k _ => (sp_C_6_B_bd 1 _).1) m, lane_sliceL_lt (fun k _ => (sp_C_6_B_bd 1 _).2) m⟩) t
    have heq : (laneInt 80 (zone_C_13_bs.getD 1 (0, 0)).1 (zone_C_13_bs.getD 1 (0, 0)).2 t : ℝ) = (([(sliceL 80 3328 256 sp_C_2_Bp_1, sliceL 80 3328 256 sp_C_2_Bm_1), (sliceL 80 3328 256 sp_C_3_Bp_1, sliceL 80 3328 256 sp_C_3_Bm_1), (sliceL 80 3328 256 sp_C_4_Bp_1, sliceL 80 3328 256 sp_C_4_Bm_1), (sliceL 80 3328 256 sp_C_5_Bp_1, sliceL 80 3328 256 sp_C_5_Bm_1), (sliceL 80 3328 256 sp_C_6_Bp_1, sliceL 80 3328 256 sp_C_6_Bm_1)].map fun pm => laneInt 80 pm.1 pm.2 t).sum : ℝ) := by change (laneInt 80 z_C_13_bp_1 z_C_13_bm_1 t : ℝ) = _; rw [z_C_13_bp_1_eq, z_C_13_bm_1_eq]; exact_mod_cast hsl
    rw [heq]; simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, Int.cast_add, laneInt_sliceL 80 3328 256 _ _ t _ht, show 3328 + t = j - 2048 by omega, sp_C_2_BpFn, sp_C_2_BmFn, sp_C_3_BpFn, sp_C_3_BmFn, sp_C_4_BpFn, sp_C_4_BmFn, sp_C_5_BpFn, sp_C_5_BmFn, sp_C_6_BpFn, sp_C_6_BmFn]; norm_num; ring
  | 2 =>
    have hsl := sum_list_laneInt (W := 80) (B := 74) (by omega) [(sliceL 80 3328 256 sp_C_2_Bp_2, sliceL 80 3328 256 sp_C_2_Bm_2), (sliceL 80 3328 256 sp_C_3_Bp_2, sliceL 80 3328 256 sp_C_3_Bm_2), (sliceL 80 3328 256 sp_C_4_Bp_2, sliceL 80 3328 256 sp_C_4_Bm_2), (sliceL 80 3328 256 sp_C_5_Bp_2, sliceL 80 3328 256 sp_C_5_Bm_2), (sliceL 80 3328 256 sp_C_6_Bp_2, sliceL 80 3328 256 sp_C_6_Bm_2)] (by norm_num) (fun pm hpm => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hpm
      rcases hpm with rfl | rfl | rfl | rfl | rfl
      · exact fun m => ⟨lane_sliceL_lt (fun k _ => (sp_C_2_B_bd 2 _).1) m, lane_sliceL_lt (fun k _ => (sp_C_2_B_bd 2 _).2) m⟩
      · exact fun m => ⟨lane_sliceL_lt (fun k _ => (sp_C_3_B_bd 2 _).1) m, lane_sliceL_lt (fun k _ => (sp_C_3_B_bd 2 _).2) m⟩
      · exact fun m => ⟨lane_sliceL_lt (fun k _ => (sp_C_4_B_bd 2 _).1) m, lane_sliceL_lt (fun k _ => (sp_C_4_B_bd 2 _).2) m⟩
      · exact fun m => ⟨lane_sliceL_lt (fun k _ => (sp_C_5_B_bd 2 _).1) m, lane_sliceL_lt (fun k _ => (sp_C_5_B_bd 2 _).2) m⟩
      · exact fun m => ⟨lane_sliceL_lt (fun k _ => (sp_C_6_B_bd 2 _).1) m, lane_sliceL_lt (fun k _ => (sp_C_6_B_bd 2 _).2) m⟩) t
    have heq : (laneInt 80 (zone_C_13_bs.getD 2 (0, 0)).1 (zone_C_13_bs.getD 2 (0, 0)).2 t : ℝ) = (([(sliceL 80 3328 256 sp_C_2_Bp_2, sliceL 80 3328 256 sp_C_2_Bm_2), (sliceL 80 3328 256 sp_C_3_Bp_2, sliceL 80 3328 256 sp_C_3_Bm_2), (sliceL 80 3328 256 sp_C_4_Bp_2, sliceL 80 3328 256 sp_C_4_Bm_2), (sliceL 80 3328 256 sp_C_5_Bp_2, sliceL 80 3328 256 sp_C_5_Bm_2), (sliceL 80 3328 256 sp_C_6_Bp_2, sliceL 80 3328 256 sp_C_6_Bm_2)].map fun pm => laneInt 80 pm.1 pm.2 t).sum : ℝ) := by change (laneInt 80 z_C_13_bp_2 z_C_13_bm_2 t : ℝ) = _; rw [z_C_13_bp_2_eq, z_C_13_bm_2_eq]; exact_mod_cast hsl
    rw [heq]; simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, Int.cast_add, laneInt_sliceL 80 3328 256 _ _ t _ht, show 3328 + t = j - 2048 by omega, sp_C_2_BpFn, sp_C_2_BmFn, sp_C_3_BpFn, sp_C_3_BmFn, sp_C_4_BpFn, sp_C_4_BmFn, sp_C_5_BpFn, sp_C_5_BmFn, sp_C_6_BpFn, sp_C_6_BmFn]; norm_num; ring
  | 3 =>
    have hsl := sum_list_laneInt (W := 80) (B := 74) (by omega) [(sliceL 80 3328 256 sp_C_2_Bp_3, sliceL 80 3328 256 sp_C_2_Bm_3), (sliceL 80 3328 256 sp_C_3_Bp_3, sliceL 80 3328 256 sp_C_3_Bm_3), (sliceL 80 3328 256 sp_C_4_Bp_3, sliceL 80 3328 256 sp_C_4_Bm_3), (sliceL 80 3328 256 sp_C_5_Bp_3, sliceL 80 3328 256 sp_C_5_Bm_3), (sliceL 80 3328 256 sp_C_6_Bp_3, sliceL 80 3328 256 sp_C_6_Bm_3)] (by norm_num) (fun pm hpm => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hpm
      rcases hpm with rfl | rfl | rfl | rfl | rfl
      · exact fun m => ⟨lane_sliceL_lt (fun k _ => (sp_C_2_B_bd 3 _).1) m, lane_sliceL_lt (fun k _ => (sp_C_2_B_bd 3 _).2) m⟩
      · exact fun m => ⟨lane_sliceL_lt (fun k _ => (sp_C_3_B_bd 3 _).1) m, lane_sliceL_lt (fun k _ => (sp_C_3_B_bd 3 _).2) m⟩
      · exact fun m => ⟨lane_sliceL_lt (fun k _ => (sp_C_4_B_bd 3 _).1) m, lane_sliceL_lt (fun k _ => (sp_C_4_B_bd 3 _).2) m⟩
      · exact fun m => ⟨lane_sliceL_lt (fun k _ => (sp_C_5_B_bd 3 _).1) m, lane_sliceL_lt (fun k _ => (sp_C_5_B_bd 3 _).2) m⟩
      · exact fun m => ⟨lane_sliceL_lt (fun k _ => (sp_C_6_B_bd 3 _).1) m, lane_sliceL_lt (fun k _ => (sp_C_6_B_bd 3 _).2) m⟩) t
    have heq : (laneInt 80 (zone_C_13_bs.getD 3 (0, 0)).1 (zone_C_13_bs.getD 3 (0, 0)).2 t : ℝ) = (([(sliceL 80 3328 256 sp_C_2_Bp_3, sliceL 80 3328 256 sp_C_2_Bm_3), (sliceL 80 3328 256 sp_C_3_Bp_3, sliceL 80 3328 256 sp_C_3_Bm_3), (sliceL 80 3328 256 sp_C_4_Bp_3, sliceL 80 3328 256 sp_C_4_Bm_3), (sliceL 80 3328 256 sp_C_5_Bp_3, sliceL 80 3328 256 sp_C_5_Bm_3), (sliceL 80 3328 256 sp_C_6_Bp_3, sliceL 80 3328 256 sp_C_6_Bm_3)].map fun pm => laneInt 80 pm.1 pm.2 t).sum : ℝ) := by change (laneInt 80 z_C_13_bp_3 z_C_13_bm_3 t : ℝ) = _; rw [z_C_13_bp_3_eq, z_C_13_bm_3_eq]; exact_mod_cast hsl
    rw [heq]; simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, Int.cast_add, laneInt_sliceL 80 3328 256 _ _ t _ht, show 3328 + t = j - 2048 by omega, sp_C_2_BpFn, sp_C_2_BmFn, sp_C_3_BpFn, sp_C_3_BmFn, sp_C_4_BpFn, sp_C_4_BmFn, sp_C_5_BpFn, sp_C_5_BmFn, sp_C_6_BpFn, sp_C_6_BmFn]; norm_num; ring
  | 4 =>
    have hsl := sum_list_laneInt (W := 80) (B := 74) (by omega) [(sliceL 80 3328 256 sp_C_2_Bp_4, sliceL 80 3328 256 sp_C_2_Bm_4), (sliceL 80 3328 256 sp_C_3_Bp_4, sliceL 80 3328 256 sp_C_3_Bm_4), (sliceL 80 3328 256 sp_C_4_Bp_4, sliceL 80 3328 256 sp_C_4_Bm_4), (sliceL 80 3328 256 sp_C_5_Bp_4, sliceL 80 3328 256 sp_C_5_Bm_4), (sliceL 80 3328 256 sp_C_6_Bp_4, sliceL 80 3328 256 sp_C_6_Bm_4)] (by norm_num) (fun pm hpm => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hpm
      rcases hpm with rfl | rfl | rfl | rfl | rfl
      · exact fun m => ⟨lane_sliceL_lt (fun k _ => (sp_C_2_B_bd 4 _).1) m, lane_sliceL_lt (fun k _ => (sp_C_2_B_bd 4 _).2) m⟩
      · exact fun m => ⟨lane_sliceL_lt (fun k _ => (sp_C_3_B_bd 4 _).1) m, lane_sliceL_lt (fun k _ => (sp_C_3_B_bd 4 _).2) m⟩
      · exact fun m => ⟨lane_sliceL_lt (fun k _ => (sp_C_4_B_bd 4 _).1) m, lane_sliceL_lt (fun k _ => (sp_C_4_B_bd 4 _).2) m⟩
      · exact fun m => ⟨lane_sliceL_lt (fun k _ => (sp_C_5_B_bd 4 _).1) m, lane_sliceL_lt (fun k _ => (sp_C_5_B_bd 4 _).2) m⟩
      · exact fun m => ⟨lane_sliceL_lt (fun k _ => (sp_C_6_B_bd 4 _).1) m, lane_sliceL_lt (fun k _ => (sp_C_6_B_bd 4 _).2) m⟩) t
    have heq : (laneInt 80 (zone_C_13_bs.getD 4 (0, 0)).1 (zone_C_13_bs.getD 4 (0, 0)).2 t : ℝ) = (([(sliceL 80 3328 256 sp_C_2_Bp_4, sliceL 80 3328 256 sp_C_2_Bm_4), (sliceL 80 3328 256 sp_C_3_Bp_4, sliceL 80 3328 256 sp_C_3_Bm_4), (sliceL 80 3328 256 sp_C_4_Bp_4, sliceL 80 3328 256 sp_C_4_Bm_4), (sliceL 80 3328 256 sp_C_5_Bp_4, sliceL 80 3328 256 sp_C_5_Bm_4), (sliceL 80 3328 256 sp_C_6_Bp_4, sliceL 80 3328 256 sp_C_6_Bm_4)].map fun pm => laneInt 80 pm.1 pm.2 t).sum : ℝ) := by change (laneInt 80 z_C_13_bp_4 z_C_13_bm_4 t : ℝ) = _; rw [z_C_13_bp_4_eq, z_C_13_bm_4_eq]; exact_mod_cast hsl
    rw [heq]; simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, Int.cast_add, laneInt_sliceL 80 3328 256 _ _ t _ht, show 3328 + t = j - 2048 by omega, sp_C_2_BpFn, sp_C_2_BmFn, sp_C_3_BpFn, sp_C_3_BmFn, sp_C_4_BpFn, sp_C_4_BmFn, sp_C_5_BpFn, sp_C_5_BmFn, sp_C_6_BpFn, sp_C_6_BmFn]; norm_num; ring
  | 5 =>
    have hsl := sum_list_laneInt (W := 80) (B := 74) (by omega) [(sliceL 80 3328 256 sp_C_2_Bp_5, sliceL 80 3328 256 sp_C_2_Bm_5), (sliceL 80 3328 256 sp_C_3_Bp_5, sliceL 80 3328 256 sp_C_3_Bm_5), (sliceL 80 3328 256 sp_C_4_Bp_5, sliceL 80 3328 256 sp_C_4_Bm_5), (sliceL 80 3328 256 sp_C_5_Bp_5, sliceL 80 3328 256 sp_C_5_Bm_5), (sliceL 80 3328 256 sp_C_6_Bp_5, sliceL 80 3328 256 sp_C_6_Bm_5)] (by norm_num) (fun pm hpm => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hpm
      rcases hpm with rfl | rfl | rfl | rfl | rfl
      · exact fun m => ⟨lane_sliceL_lt (fun k _ => (sp_C_2_B_bd 5 _).1) m, lane_sliceL_lt (fun k _ => (sp_C_2_B_bd 5 _).2) m⟩
      · exact fun m => ⟨lane_sliceL_lt (fun k _ => (sp_C_3_B_bd 5 _).1) m, lane_sliceL_lt (fun k _ => (sp_C_3_B_bd 5 _).2) m⟩
      · exact fun m => ⟨lane_sliceL_lt (fun k _ => (sp_C_4_B_bd 5 _).1) m, lane_sliceL_lt (fun k _ => (sp_C_4_B_bd 5 _).2) m⟩
      · exact fun m => ⟨lane_sliceL_lt (fun k _ => (sp_C_5_B_bd 5 _).1) m, lane_sliceL_lt (fun k _ => (sp_C_5_B_bd 5 _).2) m⟩
      · exact fun m => ⟨lane_sliceL_lt (fun k _ => (sp_C_6_B_bd 5 _).1) m, lane_sliceL_lt (fun k _ => (sp_C_6_B_bd 5 _).2) m⟩) t
    have heq : (laneInt 80 (zone_C_13_bs.getD 5 (0, 0)).1 (zone_C_13_bs.getD 5 (0, 0)).2 t : ℝ) = (([(sliceL 80 3328 256 sp_C_2_Bp_5, sliceL 80 3328 256 sp_C_2_Bm_5), (sliceL 80 3328 256 sp_C_3_Bp_5, sliceL 80 3328 256 sp_C_3_Bm_5), (sliceL 80 3328 256 sp_C_4_Bp_5, sliceL 80 3328 256 sp_C_4_Bm_5), (sliceL 80 3328 256 sp_C_5_Bp_5, sliceL 80 3328 256 sp_C_5_Bm_5), (sliceL 80 3328 256 sp_C_6_Bp_5, sliceL 80 3328 256 sp_C_6_Bm_5)].map fun pm => laneInt 80 pm.1 pm.2 t).sum : ℝ) := by change (laneInt 80 z_C_13_bp_5 z_C_13_bm_5 t : ℝ) = _; rw [z_C_13_bp_5_eq, z_C_13_bm_5_eq]; exact_mod_cast hsl
    rw [heq]; simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, Int.cast_add, laneInt_sliceL 80 3328 256 _ _ t _ht, show 3328 + t = j - 2048 by omega, sp_C_2_BpFn, sp_C_2_BmFn, sp_C_3_BpFn, sp_C_3_BmFn, sp_C_4_BpFn, sp_C_4_BmFn, sp_C_5_BpFn, sp_C_5_BmFn, sp_C_6_BpFn, sp_C_6_BmFn]; norm_num; ring
  | 6 =>
    have hsl := sum_list_laneInt (W := 80) (B := 74) (by omega) [(sliceL 80 3328 256 sp_C_2_Bp_6, sliceL 80 3328 256 sp_C_2_Bm_6), (sliceL 80 3328 256 sp_C_3_Bp_6, sliceL 80 3328 256 sp_C_3_Bm_6), (sliceL 80 3328 256 sp_C_4_Bp_6, sliceL 80 3328 256 sp_C_4_Bm_6), (sliceL 80 3328 256 sp_C_5_Bp_6, sliceL 80 3328 256 sp_C_5_Bm_6), (sliceL 80 3328 256 sp_C_6_Bp_6, sliceL 80 3328 256 sp_C_6_Bm_6)] (by norm_num) (fun pm hpm => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hpm
      rcases hpm with rfl | rfl | rfl | rfl | rfl
      · exact fun m => ⟨lane_sliceL_lt (fun k _ => (sp_C_2_B_bd 6 _).1) m, lane_sliceL_lt (fun k _ => (sp_C_2_B_bd 6 _).2) m⟩
      · exact fun m => ⟨lane_sliceL_lt (fun k _ => (sp_C_3_B_bd 6 _).1) m, lane_sliceL_lt (fun k _ => (sp_C_3_B_bd 6 _).2) m⟩
      · exact fun m => ⟨lane_sliceL_lt (fun k _ => (sp_C_4_B_bd 6 _).1) m, lane_sliceL_lt (fun k _ => (sp_C_4_B_bd 6 _).2) m⟩
      · exact fun m => ⟨lane_sliceL_lt (fun k _ => (sp_C_5_B_bd 6 _).1) m, lane_sliceL_lt (fun k _ => (sp_C_5_B_bd 6 _).2) m⟩
      · exact fun m => ⟨lane_sliceL_lt (fun k _ => (sp_C_6_B_bd 6 _).1) m, lane_sliceL_lt (fun k _ => (sp_C_6_B_bd 6 _).2) m⟩) t
    have heq : (laneInt 80 (zone_C_13_bs.getD 6 (0, 0)).1 (zone_C_13_bs.getD 6 (0, 0)).2 t : ℝ) = (([(sliceL 80 3328 256 sp_C_2_Bp_6, sliceL 80 3328 256 sp_C_2_Bm_6), (sliceL 80 3328 256 sp_C_3_Bp_6, sliceL 80 3328 256 sp_C_3_Bm_6), (sliceL 80 3328 256 sp_C_4_Bp_6, sliceL 80 3328 256 sp_C_4_Bm_6), (sliceL 80 3328 256 sp_C_5_Bp_6, sliceL 80 3328 256 sp_C_5_Bm_6), (sliceL 80 3328 256 sp_C_6_Bp_6, sliceL 80 3328 256 sp_C_6_Bm_6)].map fun pm => laneInt 80 pm.1 pm.2 t).sum : ℝ) := by change (laneInt 80 z_C_13_bp_6 z_C_13_bm_6 t : ℝ) = _; rw [z_C_13_bp_6_eq, z_C_13_bm_6_eq]; exact_mod_cast hsl
    rw [heq]; simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, Int.cast_add, laneInt_sliceL 80 3328 256 _ _ t _ht, show 3328 + t = j - 2048 by omega, sp_C_2_BpFn, sp_C_2_BmFn, sp_C_3_BpFn, sp_C_3_BmFn, sp_C_4_BpFn, sp_C_4_BmFn, sp_C_5_BpFn, sp_C_5_BmFn, sp_C_6_BpFn, sp_C_6_BmFn]; norm_num; ring
  | 7 =>
    have hsl := sum_list_laneInt (W := 80) (B := 74) (by omega) [(sliceL 80 3328 256 sp_C_2_Bp_7, sliceL 80 3328 256 sp_C_2_Bm_7), (sliceL 80 3328 256 sp_C_3_Bp_7, sliceL 80 3328 256 sp_C_3_Bm_7), (sliceL 80 3328 256 sp_C_4_Bp_7, sliceL 80 3328 256 sp_C_4_Bm_7), (sliceL 80 3328 256 sp_C_5_Bp_7, sliceL 80 3328 256 sp_C_5_Bm_7), (sliceL 80 3328 256 sp_C_6_Bp_7, sliceL 80 3328 256 sp_C_6_Bm_7)] (by norm_num) (fun pm hpm => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hpm
      rcases hpm with rfl | rfl | rfl | rfl | rfl
      · exact fun m => ⟨lane_sliceL_lt (fun k _ => (sp_C_2_B_bd 7 _).1) m, lane_sliceL_lt (fun k _ => (sp_C_2_B_bd 7 _).2) m⟩
      · exact fun m => ⟨lane_sliceL_lt (fun k _ => (sp_C_3_B_bd 7 _).1) m, lane_sliceL_lt (fun k _ => (sp_C_3_B_bd 7 _).2) m⟩
      · exact fun m => ⟨lane_sliceL_lt (fun k _ => (sp_C_4_B_bd 7 _).1) m, lane_sliceL_lt (fun k _ => (sp_C_4_B_bd 7 _).2) m⟩
      · exact fun m => ⟨lane_sliceL_lt (fun k _ => (sp_C_5_B_bd 7 _).1) m, lane_sliceL_lt (fun k _ => (sp_C_5_B_bd 7 _).2) m⟩
      · exact fun m => ⟨lane_sliceL_lt (fun k _ => (sp_C_6_B_bd 7 _).1) m, lane_sliceL_lt (fun k _ => (sp_C_6_B_bd 7 _).2) m⟩) t
    have heq : (laneInt 80 (zone_C_13_bs.getD 7 (0, 0)).1 (zone_C_13_bs.getD 7 (0, 0)).2 t : ℝ) = (([(sliceL 80 3328 256 sp_C_2_Bp_7, sliceL 80 3328 256 sp_C_2_Bm_7), (sliceL 80 3328 256 sp_C_3_Bp_7, sliceL 80 3328 256 sp_C_3_Bm_7), (sliceL 80 3328 256 sp_C_4_Bp_7, sliceL 80 3328 256 sp_C_4_Bm_7), (sliceL 80 3328 256 sp_C_5_Bp_7, sliceL 80 3328 256 sp_C_5_Bm_7), (sliceL 80 3328 256 sp_C_6_Bp_7, sliceL 80 3328 256 sp_C_6_Bm_7)].map fun pm => laneInt 80 pm.1 pm.2 t).sum : ℝ) := by change (laneInt 80 z_C_13_bp_7 z_C_13_bm_7 t : ℝ) = _; rw [z_C_13_bp_7_eq, z_C_13_bm_7_eq]; exact_mod_cast hsl
    rw [heq]; simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, Int.cast_add, laneInt_sliceL 80 3328 256 _ _ t _ht, show 3328 + t = j - 2048 by omega, sp_C_2_BpFn, sp_C_2_BmFn, sp_C_3_BpFn, sp_C_3_BmFn, sp_C_4_BpFn, sp_C_4_BmFn, sp_C_5_BpFn, sp_C_5_BmFn, sp_C_6_BpFn, sp_C_6_BmFn]; norm_num; ring
  | 8 =>
    have hsl := sum_list_laneInt (W := 80) (B := 74) (by omega) [(sliceL 80 3328 256 sp_C_2_Bp_8, sliceL 80 3328 256 sp_C_2_Bm_8), (sliceL 80 3328 256 sp_C_3_Bp_8, sliceL 80 3328 256 sp_C_3_Bm_8), (sliceL 80 3328 256 sp_C_4_Bp_8, sliceL 80 3328 256 sp_C_4_Bm_8), (sliceL 80 3328 256 sp_C_5_Bp_8, sliceL 80 3328 256 sp_C_5_Bm_8), (sliceL 80 3328 256 sp_C_6_Bp_8, sliceL 80 3328 256 sp_C_6_Bm_8)] (by norm_num) (fun pm hpm => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hpm
      rcases hpm with rfl | rfl | rfl | rfl | rfl
      · exact fun m => ⟨lane_sliceL_lt (fun k _ => (sp_C_2_B_bd 8 _).1) m, lane_sliceL_lt (fun k _ => (sp_C_2_B_bd 8 _).2) m⟩
      · exact fun m => ⟨lane_sliceL_lt (fun k _ => (sp_C_3_B_bd 8 _).1) m, lane_sliceL_lt (fun k _ => (sp_C_3_B_bd 8 _).2) m⟩
      · exact fun m => ⟨lane_sliceL_lt (fun k _ => (sp_C_4_B_bd 8 _).1) m, lane_sliceL_lt (fun k _ => (sp_C_4_B_bd 8 _).2) m⟩
      · exact fun m => ⟨lane_sliceL_lt (fun k _ => (sp_C_5_B_bd 8 _).1) m, lane_sliceL_lt (fun k _ => (sp_C_5_B_bd 8 _).2) m⟩
      · exact fun m => ⟨lane_sliceL_lt (fun k _ => (sp_C_6_B_bd 8 _).1) m, lane_sliceL_lt (fun k _ => (sp_C_6_B_bd 8 _).2) m⟩) t
    have heq : (laneInt 80 (zone_C_13_bs.getD 8 (0, 0)).1 (zone_C_13_bs.getD 8 (0, 0)).2 t : ℝ) = (([(sliceL 80 3328 256 sp_C_2_Bp_8, sliceL 80 3328 256 sp_C_2_Bm_8), (sliceL 80 3328 256 sp_C_3_Bp_8, sliceL 80 3328 256 sp_C_3_Bm_8), (sliceL 80 3328 256 sp_C_4_Bp_8, sliceL 80 3328 256 sp_C_4_Bm_8), (sliceL 80 3328 256 sp_C_5_Bp_8, sliceL 80 3328 256 sp_C_5_Bm_8), (sliceL 80 3328 256 sp_C_6_Bp_8, sliceL 80 3328 256 sp_C_6_Bm_8)].map fun pm => laneInt 80 pm.1 pm.2 t).sum : ℝ) := by change (laneInt 80 z_C_13_bp_8 z_C_13_bm_8 t : ℝ) = _; rw [z_C_13_bp_8_eq, z_C_13_bm_8_eq]; exact_mod_cast hsl
    rw [heq]; simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, Int.cast_add, laneInt_sliceL 80 3328 256 _ _ t _ht, show 3328 + t = j - 2048 by omega, sp_C_2_BpFn, sp_C_2_BmFn, sp_C_3_BpFn, sp_C_3_BmFn, sp_C_4_BpFn, sp_C_4_BmFn, sp_C_5_BpFn, sp_C_5_BmFn, sp_C_6_BpFn, sp_C_6_BmFn]; norm_num; ring
  | 9 =>
    have hsl := sum_list_laneInt (W := 80) (B := 74) (by omega) [(sliceL 80 3328 256 sp_C_2_Bp_9, sliceL 80 3328 256 sp_C_2_Bm_9), (sliceL 80 3328 256 sp_C_3_Bp_9, sliceL 80 3328 256 sp_C_3_Bm_9), (sliceL 80 3328 256 sp_C_4_Bp_9, sliceL 80 3328 256 sp_C_4_Bm_9), (sliceL 80 3328 256 sp_C_5_Bp_9, sliceL 80 3328 256 sp_C_5_Bm_9), (sliceL 80 3328 256 sp_C_6_Bp_9, sliceL 80 3328 256 sp_C_6_Bm_9)] (by norm_num) (fun pm hpm => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hpm
      rcases hpm with rfl | rfl | rfl | rfl | rfl
      · exact fun m => ⟨lane_sliceL_lt (fun k _ => (sp_C_2_B_bd 9 _).1) m, lane_sliceL_lt (fun k _ => (sp_C_2_B_bd 9 _).2) m⟩
      · exact fun m => ⟨lane_sliceL_lt (fun k _ => (sp_C_3_B_bd 9 _).1) m, lane_sliceL_lt (fun k _ => (sp_C_3_B_bd 9 _).2) m⟩
      · exact fun m => ⟨lane_sliceL_lt (fun k _ => (sp_C_4_B_bd 9 _).1) m, lane_sliceL_lt (fun k _ => (sp_C_4_B_bd 9 _).2) m⟩
      · exact fun m => ⟨lane_sliceL_lt (fun k _ => (sp_C_5_B_bd 9 _).1) m, lane_sliceL_lt (fun k _ => (sp_C_5_B_bd 9 _).2) m⟩
      · exact fun m => ⟨lane_sliceL_lt (fun k _ => (sp_C_6_B_bd 9 _).1) m, lane_sliceL_lt (fun k _ => (sp_C_6_B_bd 9 _).2) m⟩) t
    have heq : (laneInt 80 (zone_C_13_bs.getD 9 (0, 0)).1 (zone_C_13_bs.getD 9 (0, 0)).2 t : ℝ) = (([(sliceL 80 3328 256 sp_C_2_Bp_9, sliceL 80 3328 256 sp_C_2_Bm_9), (sliceL 80 3328 256 sp_C_3_Bp_9, sliceL 80 3328 256 sp_C_3_Bm_9), (sliceL 80 3328 256 sp_C_4_Bp_9, sliceL 80 3328 256 sp_C_4_Bm_9), (sliceL 80 3328 256 sp_C_5_Bp_9, sliceL 80 3328 256 sp_C_5_Bm_9), (sliceL 80 3328 256 sp_C_6_Bp_9, sliceL 80 3328 256 sp_C_6_Bm_9)].map fun pm => laneInt 80 pm.1 pm.2 t).sum : ℝ) := by change (laneInt 80 z_C_13_bp_9 z_C_13_bm_9 t : ℝ) = _; rw [z_C_13_bp_9_eq, z_C_13_bm_9_eq]; exact_mod_cast hsl
    rw [heq]; simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, Int.cast_add, laneInt_sliceL 80 3328 256 _ _ t _ht, show 3328 + t = j - 2048 by omega, sp_C_2_BpFn, sp_C_2_BmFn, sp_C_3_BpFn, sp_C_3_BmFn, sp_C_4_BpFn, sp_C_4_BmFn, sp_C_5_BpFn, sp_C_5_BmFn, sp_C_6_BpFn, sp_C_6_BmFn]; norm_num; ring
  | 10 =>
    have hsl := sum_list_laneInt (W := 80) (B := 74) (by omega) [(sliceL 80 3328 256 sp_C_3_Bp_10, sliceL 80 3328 256 sp_C_3_Bm_10), (sliceL 80 3328 256 sp_C_4_Bp_10, sliceL 80 3328 256 sp_C_4_Bm_10), (sliceL 80 3328 256 sp_C_5_Bp_10, sliceL 80 3328 256 sp_C_5_Bm_10), (sliceL 80 3328 256 sp_C_6_Bp_10, sliceL 80 3328 256 sp_C_6_Bm_10)] (by norm_num) (fun pm hpm => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hpm
      rcases hpm with rfl | rfl | rfl | rfl
      · exact fun m => ⟨lane_sliceL_lt (fun k _ => (sp_C_3_B_bd 10 _).1) m, lane_sliceL_lt (fun k _ => (sp_C_3_B_bd 10 _).2) m⟩
      · exact fun m => ⟨lane_sliceL_lt (fun k _ => (sp_C_4_B_bd 10 _).1) m, lane_sliceL_lt (fun k _ => (sp_C_4_B_bd 10 _).2) m⟩
      · exact fun m => ⟨lane_sliceL_lt (fun k _ => (sp_C_5_B_bd 10 _).1) m, lane_sliceL_lt (fun k _ => (sp_C_5_B_bd 10 _).2) m⟩
      · exact fun m => ⟨lane_sliceL_lt (fun k _ => (sp_C_6_B_bd 10 _).1) m, lane_sliceL_lt (fun k _ => (sp_C_6_B_bd 10 _).2) m⟩) t
    have heq : (laneInt 80 (zone_C_13_bs.getD 10 (0, 0)).1 (zone_C_13_bs.getD 10 (0, 0)).2 t : ℝ) = (([(sliceL 80 3328 256 sp_C_3_Bp_10, sliceL 80 3328 256 sp_C_3_Bm_10), (sliceL 80 3328 256 sp_C_4_Bp_10, sliceL 80 3328 256 sp_C_4_Bm_10), (sliceL 80 3328 256 sp_C_5_Bp_10, sliceL 80 3328 256 sp_C_5_Bm_10), (sliceL 80 3328 256 sp_C_6_Bp_10, sliceL 80 3328 256 sp_C_6_Bm_10)].map fun pm => laneInt 80 pm.1 pm.2 t).sum : ℝ) := by change (laneInt 80 z_C_13_bp_10 z_C_13_bm_10 t : ℝ) = _; rw [z_C_13_bp_10_eq, z_C_13_bm_10_eq]; exact_mod_cast hsl
    rw [heq]; simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, Int.cast_add, laneInt_sliceL 80 3328 256 _ _ t _ht, show 3328 + t = j - 2048 by omega, sp_C_3_BpFn, sp_C_3_BmFn, sp_C_4_BpFn, sp_C_4_BmFn, sp_C_5_BpFn, sp_C_5_BmFn, sp_C_6_BpFn, sp_C_6_BmFn]; norm_num; ring
  | 11 =>
    have hsl := sum_list_laneInt (W := 80) (B := 74) (by omega) [(sliceL 80 3328 256 sp_C_3_Bp_11, sliceL 80 3328 256 sp_C_3_Bm_11), (sliceL 80 3328 256 sp_C_4_Bp_11, sliceL 80 3328 256 sp_C_4_Bm_11), (sliceL 80 3328 256 sp_C_5_Bp_11, sliceL 80 3328 256 sp_C_5_Bm_11), (sliceL 80 3328 256 sp_C_6_Bp_11, sliceL 80 3328 256 sp_C_6_Bm_11)] (by norm_num) (fun pm hpm => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hpm
      rcases hpm with rfl | rfl | rfl | rfl
      · exact fun m => ⟨lane_sliceL_lt (fun k _ => (sp_C_3_B_bd 11 _).1) m, lane_sliceL_lt (fun k _ => (sp_C_3_B_bd 11 _).2) m⟩
      · exact fun m => ⟨lane_sliceL_lt (fun k _ => (sp_C_4_B_bd 11 _).1) m, lane_sliceL_lt (fun k _ => (sp_C_4_B_bd 11 _).2) m⟩
      · exact fun m => ⟨lane_sliceL_lt (fun k _ => (sp_C_5_B_bd 11 _).1) m, lane_sliceL_lt (fun k _ => (sp_C_5_B_bd 11 _).2) m⟩
      · exact fun m => ⟨lane_sliceL_lt (fun k _ => (sp_C_6_B_bd 11 _).1) m, lane_sliceL_lt (fun k _ => (sp_C_6_B_bd 11 _).2) m⟩) t
    have heq : (laneInt 80 (zone_C_13_bs.getD 11 (0, 0)).1 (zone_C_13_bs.getD 11 (0, 0)).2 t : ℝ) = (([(sliceL 80 3328 256 sp_C_3_Bp_11, sliceL 80 3328 256 sp_C_3_Bm_11), (sliceL 80 3328 256 sp_C_4_Bp_11, sliceL 80 3328 256 sp_C_4_Bm_11), (sliceL 80 3328 256 sp_C_5_Bp_11, sliceL 80 3328 256 sp_C_5_Bm_11), (sliceL 80 3328 256 sp_C_6_Bp_11, sliceL 80 3328 256 sp_C_6_Bm_11)].map fun pm => laneInt 80 pm.1 pm.2 t).sum : ℝ) := by change (laneInt 80 z_C_13_bp_11 z_C_13_bm_11 t : ℝ) = _; rw [z_C_13_bp_11_eq, z_C_13_bm_11_eq]; exact_mod_cast hsl
    rw [heq]; simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, Int.cast_add, laneInt_sliceL 80 3328 256 _ _ t _ht, show 3328 + t = j - 2048 by omega, sp_C_3_BpFn, sp_C_3_BmFn, sp_C_4_BpFn, sp_C_4_BmFn, sp_C_5_BpFn, sp_C_5_BmFn, sp_C_6_BpFn, sp_C_6_BmFn]; norm_num; ring
  | 12 =>
    have hsl := sum_list_laneInt (W := 80) (B := 74) (by omega) [(sliceL 80 3328 256 sp_C_4_Bp_12, sliceL 80 3328 256 sp_C_4_Bm_12), (sliceL 80 3328 256 sp_C_5_Bp_12, sliceL 80 3328 256 sp_C_5_Bm_12), (sliceL 80 3328 256 sp_C_6_Bp_12, sliceL 80 3328 256 sp_C_6_Bm_12)] (by norm_num) (fun pm hpm => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hpm
      rcases hpm with rfl | rfl | rfl
      · exact fun m => ⟨lane_sliceL_lt (fun k _ => (sp_C_4_B_bd 12 _).1) m, lane_sliceL_lt (fun k _ => (sp_C_4_B_bd 12 _).2) m⟩
      · exact fun m => ⟨lane_sliceL_lt (fun k _ => (sp_C_5_B_bd 12 _).1) m, lane_sliceL_lt (fun k _ => (sp_C_5_B_bd 12 _).2) m⟩
      · exact fun m => ⟨lane_sliceL_lt (fun k _ => (sp_C_6_B_bd 12 _).1) m, lane_sliceL_lt (fun k _ => (sp_C_6_B_bd 12 _).2) m⟩) t
    have heq : (laneInt 80 (zone_C_13_bs.getD 12 (0, 0)).1 (zone_C_13_bs.getD 12 (0, 0)).2 t : ℝ) = (([(sliceL 80 3328 256 sp_C_4_Bp_12, sliceL 80 3328 256 sp_C_4_Bm_12), (sliceL 80 3328 256 sp_C_5_Bp_12, sliceL 80 3328 256 sp_C_5_Bm_12), (sliceL 80 3328 256 sp_C_6_Bp_12, sliceL 80 3328 256 sp_C_6_Bm_12)].map fun pm => laneInt 80 pm.1 pm.2 t).sum : ℝ) := by change (laneInt 80 z_C_13_bp_12 z_C_13_bm_12 t : ℝ) = _; rw [z_C_13_bp_12_eq, z_C_13_bm_12_eq]; exact_mod_cast hsl
    rw [heq]; simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, Int.cast_add, laneInt_sliceL 80 3328 256 _ _ t _ht, show 3328 + t = j - 2048 by omega, sp_C_4_BpFn, sp_C_4_BmFn, sp_C_5_BpFn, sp_C_5_BmFn, sp_C_6_BpFn, sp_C_6_BmFn]; norm_num; ring
  | 13 =>
    have hsl := sum_list_laneInt (W := 80) (B := 74) (by omega) [(sliceL 80 3328 256 sp_C_5_Bp_13, sliceL 80 3328 256 sp_C_5_Bm_13), (sliceL 80 3328 256 sp_C_6_Bp_13, sliceL 80 3328 256 sp_C_6_Bm_13)] (by norm_num) (fun pm hpm => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hpm
      rcases hpm with rfl | rfl
      · exact fun m => ⟨lane_sliceL_lt (fun k _ => (sp_C_5_B_bd 13 _).1) m, lane_sliceL_lt (fun k _ => (sp_C_5_B_bd 13 _).2) m⟩
      · exact fun m => ⟨lane_sliceL_lt (fun k _ => (sp_C_6_B_bd 13 _).1) m, lane_sliceL_lt (fun k _ => (sp_C_6_B_bd 13 _).2) m⟩) t
    have heq : (laneInt 80 (zone_C_13_bs.getD 13 (0, 0)).1 (zone_C_13_bs.getD 13 (0, 0)).2 t : ℝ) = (([(sliceL 80 3328 256 sp_C_5_Bp_13, sliceL 80 3328 256 sp_C_5_Bm_13), (sliceL 80 3328 256 sp_C_6_Bp_13, sliceL 80 3328 256 sp_C_6_Bm_13)].map fun pm => laneInt 80 pm.1 pm.2 t).sum : ℝ) := by change (laneInt 80 z_C_13_bp_13 z_C_13_bm_13 t : ℝ) = _; rw [z_C_13_bp_13_eq, z_C_13_bm_13_eq]; exact_mod_cast hsl
    rw [heq]; simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, Int.cast_add, laneInt_sliceL 80 3328 256 _ _ t _ht, show 3328 + t = j - 2048 by omega, sp_C_5_BpFn, sp_C_5_BmFn, sp_C_6_BpFn, sp_C_6_BmFn]; norm_num
  | 14 =>
    have hsl := sum_list_laneInt (W := 80) (B := 74) (by omega) [(sliceL 80 3328 256 sp_C_5_Bp_14, sliceL 80 3328 256 sp_C_5_Bm_14), (sliceL 80 3328 256 sp_C_6_Bp_14, sliceL 80 3328 256 sp_C_6_Bm_14)] (by norm_num) (fun pm hpm => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hpm
      rcases hpm with rfl | rfl
      · exact fun m => ⟨lane_sliceL_lt (fun k _ => (sp_C_5_B_bd 14 _).1) m, lane_sliceL_lt (fun k _ => (sp_C_5_B_bd 14 _).2) m⟩
      · exact fun m => ⟨lane_sliceL_lt (fun k _ => (sp_C_6_B_bd 14 _).1) m, lane_sliceL_lt (fun k _ => (sp_C_6_B_bd 14 _).2) m⟩) t
    have heq : (laneInt 80 (zone_C_13_bs.getD 14 (0, 0)).1 (zone_C_13_bs.getD 14 (0, 0)).2 t : ℝ) = (([(sliceL 80 3328 256 sp_C_5_Bp_14, sliceL 80 3328 256 sp_C_5_Bm_14), (sliceL 80 3328 256 sp_C_6_Bp_14, sliceL 80 3328 256 sp_C_6_Bm_14)].map fun pm => laneInt 80 pm.1 pm.2 t).sum : ℝ) := by change (laneInt 80 z_C_13_bp_14 z_C_13_bm_14 t : ℝ) = _; rw [z_C_13_bp_14_eq, z_C_13_bm_14_eq]; exact_mod_cast hsl
    rw [heq]; simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, Int.cast_add, laneInt_sliceL 80 3328 256 _ _ t _ht, show 3328 + t = j - 2048 by omega, sp_C_5_BpFn, sp_C_5_BmFn, sp_C_6_BpFn, sp_C_6_BmFn]; norm_num
  | _ + 15 => omega

lemma shard_C_13 : ∀ y : ℝ, (2 * (5376 : ℝ) - 1) / (2 * 32) ≤ y → y ≤ (2 * (5632 : ℝ) - 1) / (2 * 32) → 0 < gsum allTriples y := by
  refine grid_cover_pos (Q := 32) (j0 := 5376) (j1 := 5632) (by omega) (by omega) fun j hj1 hj2 u hu => ?_
  set t := j - 5376 with ht_def
  have ht : t < 256 := by omega
  push_cast
  set y := (j : ℝ) / 32 + u / (2 * 32) with hy_def
  have hy_ge : (2 * (5376 : ℝ) - 1) / (2 * 32) ≤ y := by (have hjR : (5376 : ℝ) ≤ j := by exact_mod_cast hj1); rw [abs_le] at hu; dsimp [y]; linarith only [hjR, hu.1]
  have hck := checkZoneShard_sound 80 3044684630023864376012322848952 8 256 zone_C_13_bs _ zone_C_13_fs zone_C_13_ok t ht hu
  have hsum_sp := shard_C_13_sp hj1 ht ht_def
  have hlen_bs : zone_C_13_bs.length = 14 + 1 := rfl
  push_cast at hck
  simp only [hlen_bs, List.map_map, Function.comp_def, Int.cast_sum, Int.cast_mul, apply_ite Int.cast, Int.cast_zero, show (18446744073709551616 : ℝ) = 2 ^ 64 by norm_num] at hck
  rw [zone_poly_split 14 (fun i => (laneInt 80 (zone_C_13_bs.getD i (0, 0)).1 (zone_C_13_bs.getD i (0, 0)).2 t : ℝ)) _ zone_C_13_fs t u] at hck
  have hsp_rew : ∑ i ∈ range (14 + 1), (laneInt 80 (zone_C_13_bs.getD i (0, 0)).1 (zone_C_13_bs.getD i (0, 0)).2 t : ℝ) / 2 ^ 64 * u ^ i = (∑ p ∈ range (9 + 1), (laneInt 80 (sp_C_2_BpFn p) (sp_C_2_BmFn p) (j - 2048) : ℝ) / 2 ^ 64 * u ^ p) + (∑ p ∈ range (11 + 1), (laneInt 80 (sp_C_3_BpFn p) (sp_C_3_BmFn p) (j - 2048) : ℝ) / 2 ^ 64 * u ^ p) + (∑ p ∈ range (12 + 1), (laneInt 80 (sp_C_4_BpFn p) (sp_C_4_BmFn p) (j - 2048) : ℝ) / 2 ^ 64 * u ^ p) + (∑ p ∈ range (14 + 1), (laneInt 80 (sp_C_5_BpFn p) (sp_C_5_BmFn p) (j - 2048) : ℝ) / 2 ^ 64 * u ^ p) + (∑ p ∈ range (14 + 1), (laneInt 80 (sp_C_6_BpFn p) (sp_C_6_BmFn p) (j - 2048) : ℝ) / 2 ^ 64 * u ^ p) := by
    have h1 : ∀ i ∈ range (14 + 1), (laneInt 80 (zone_C_13_bs.getD i (0, 0)).1 (zone_C_13_bs.getD i (0, 0)).2 t : ℝ) / 2 ^ 64 * u ^ i = (if i < 10 then (laneInt 80 (sp_C_2_BpFn i) (sp_C_2_BmFn i) (j - 2048) : ℝ) / 2 ^ 64 * u ^ i else 0) + (if i < 12 then (laneInt 80 (sp_C_3_BpFn i) (sp_C_3_BmFn i) (j - 2048) : ℝ) / 2 ^ 64 * u ^ i else 0) + (if i < 13 then (laneInt 80 (sp_C_4_BpFn i) (sp_C_4_BmFn i) (j - 2048) : ℝ) / 2 ^ 64 * u ^ i else 0) + (if i < 15 then (laneInt 80 (sp_C_5_BpFn i) (sp_C_5_BmFn i) (j - 2048) : ℝ) / 2 ^ 64 * u ^ i else 0) + (if i < 15 then (laneInt 80 (sp_C_6_BpFn i) (sp_C_6_BmFn i) (j - 2048) : ℝ) / 2 ^ 64 * u ^ i else 0) := fun i hi => by rw [hsum_sp i (Finset.mem_range.mp hi)]; simp only [add_div, add_mul, ite_div, zero_div, ite_mul, zero_mul]
    rw [Finset.sum_congr rfl h1]; simp only [Finset.sum_add_distrib]
    rw [sum_range_ite_lt_C (14 + 1) (9 + 1) _ (by omega), sum_range_ite_lt_C (14 + 1) (11 + 1) _ (by omega), sum_range_ite_lt_C (14 + 1) (12 + 1) _ (by omega), sum_range_ite_lt_C (14 + 1) (14 + 1) _ (by omega), sum_range_ite_lt_C (14 + 1) (14 + 1) _ (by omega)]
  have hg_eq := allTriples_eq_C y
  have hcTf := cT_ft_abs_le (y := y) (by linarith only [hy_ge])
  rw [z_C_13_tf_eq] at hck
  have htf_l : (lane 80 (sliceL 80 256 256 tf_zoneC) t : ℝ) / 2 ^ 64 - ((5327 : ℝ) / 50000000000000000000) ≤ ((1082747501 : ℝ) / 140737488355328) * gb (1 / 1024) 220 y := by
    rw [lane_sliceL 80 256 256 tf_zoneC t ht, show 256 + t = j - 5120 by omega, tf_zoneC_lane j (by omega) (by omega)]
    rw [show y = (j : ℝ) / 32 + 1 / (2 * 32) * u by dsimp [y]; ring]
    exact tail_floor_lower (Q := 32) (j := j) (jT := 7040) (by norm_num) (by norm_num) (by omega) (by positivity) (by norm_num) hu (by norm_num) (tf_half_sound _ (by omega))
  have hsp0 := sp_om_C_0 (y := y) (by linarith only [hy_ge])
  have hft0 := ft_om_C_0 (y := y) (by linarith only [hy_ge])
  have hsp1 := sp_post_C_1 (y := y) (by linarith only [hy_ge])
  have hft1 := ft_om_C_1 (y := y) (by linarith only [hy_ge])
  have hsp2 := sp_C_2_sound (j := j) (by omega) (by omega) hu; rw [← hy_def] at hsp2
  have hft2 := ft_om_C_2 (y := y) (by linarith only [hy_ge])
  have hsp3 := sp_C_3_sound (j := j) (by omega) (by omega) hu; rw [← hy_def] at hsp3
  have hft3 := ft_om_C_3 (y := y) (by linarith only [hy_ge])
  have hsp4 := sp_C_4_sound (j := j) (by omega) (by omega) hu; rw [← hy_def] at hsp4
  have hft4 := ft_om_C_4 (y := y) (by linarith only [hy_ge])
  have hsp5 := sp_C_5_sound (j := j) (by omega) (by omega) hu; rw [← hy_def] at hsp5
  have hft5 := ft_om_C_5 (y := y) (by linarith only [hy_ge])
  have hsp6 := sp_C_6_sound (j := j) (by omega) (by omega) hu; rw [← hy_def] at hsp6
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
  simp only [zone_C_13_fs, List.map_nil, List.sum_nil, add_zero] at hck
  rw [hsp_rew] at hck
  linarith only [hck, hg_eq, htf_l, (abs_le.mp hcTf).1, (abs_le.mp hsp0).1, (abs_le.mp hft0).1, (abs_le.mp hsp1).1, (abs_le.mp hft1).1, (abs_le.mp hsp2).1, (abs_le.mp hft2).1, (abs_le.mp hsp3).1, (abs_le.mp hft3).1, (abs_le.mp hsp4).1, (abs_le.mp hft4).1, (abs_le.mp hsp5).1, (abs_le.mp hft5).1, (abs_le.mp hsp6).1, (abs_le.mp hft6).1, (abs_le.mp hsp7).1, (abs_le.mp hft7).1, (abs_le.mp hsp8).1, (abs_le.mp hft8).1, (abs_le.mp hsp9).1, (abs_le.mp hft9).1, (abs_le.mp hsp10).1, (abs_le.mp hft10).1, (abs_le.mp hsp11).1, (abs_le.mp hft11).1]

private lemma shard_C_14_sp {j t : ℕ} (_hj1 : 5632 ≤ j) (_ht : t < 256) (_ht_eq : t = j - 5632) :
    ∀ i < 15, (laneInt 80 (zone_C_14_bs.getD i (0, 0)).1 (zone_C_14_bs.getD i (0, 0)).2 t : ℝ) = (if i < 10 then (laneInt 80 (sp_C_2_BpFn i) (sp_C_2_BmFn i) (j - 2048) : ℝ) else 0) + (if i < 12 then (laneInt 80 (sp_C_3_BpFn i) (sp_C_3_BmFn i) (j - 2048) : ℝ) else 0) + (if i < 13 then (laneInt 80 (sp_C_4_BpFn i) (sp_C_4_BmFn i) (j - 2048) : ℝ) else 0) + (if i < 15 then (laneInt 80 (sp_C_5_BpFn i) (sp_C_5_BmFn i) (j - 2048) : ℝ) else 0) + (if i < 15 then (laneInt 80 (sp_C_6_BpFn i) (sp_C_6_BmFn i) (j - 2048) : ℝ) else 0) := by
  intro i hi; match i with
  | 0 =>
    have hsl := sum_list_laneInt (W := 80) (B := 74) (by omega) [(sliceL 80 3584 256 sp_C_2_Bp_0, sliceL 80 3584 256 sp_C_2_Bm_0), (sliceL 80 3584 256 sp_C_3_Bp_0, sliceL 80 3584 256 sp_C_3_Bm_0), (sliceL 80 3584 256 sp_C_4_Bp_0, sliceL 80 3584 256 sp_C_4_Bm_0), (sliceL 80 3584 256 sp_C_5_Bp_0, sliceL 80 3584 256 sp_C_5_Bm_0), (sliceL 80 3584 256 sp_C_6_Bp_0, sliceL 80 3584 256 sp_C_6_Bm_0)] (by norm_num) (fun pm hpm => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hpm
      rcases hpm with rfl | rfl | rfl | rfl | rfl
      · exact fun m => ⟨lane_sliceL_lt (fun k _ => (sp_C_2_B_bd 0 _).1) m, lane_sliceL_lt (fun k _ => (sp_C_2_B_bd 0 _).2) m⟩
      · exact fun m => ⟨lane_sliceL_lt (fun k _ => (sp_C_3_B_bd 0 _).1) m, lane_sliceL_lt (fun k _ => (sp_C_3_B_bd 0 _).2) m⟩
      · exact fun m => ⟨lane_sliceL_lt (fun k _ => (sp_C_4_B_bd 0 _).1) m, lane_sliceL_lt (fun k _ => (sp_C_4_B_bd 0 _).2) m⟩
      · exact fun m => ⟨lane_sliceL_lt (fun k _ => (sp_C_5_B_bd 0 _).1) m, lane_sliceL_lt (fun k _ => (sp_C_5_B_bd 0 _).2) m⟩
      · exact fun m => ⟨lane_sliceL_lt (fun k _ => (sp_C_6_B_bd 0 _).1) m, lane_sliceL_lt (fun k _ => (sp_C_6_B_bd 0 _).2) m⟩) t
    have heq : (laneInt 80 (zone_C_14_bs.getD 0 (0, 0)).1 (zone_C_14_bs.getD 0 (0, 0)).2 t : ℝ) = (([(sliceL 80 3584 256 sp_C_2_Bp_0, sliceL 80 3584 256 sp_C_2_Bm_0), (sliceL 80 3584 256 sp_C_3_Bp_0, sliceL 80 3584 256 sp_C_3_Bm_0), (sliceL 80 3584 256 sp_C_4_Bp_0, sliceL 80 3584 256 sp_C_4_Bm_0), (sliceL 80 3584 256 sp_C_5_Bp_0, sliceL 80 3584 256 sp_C_5_Bm_0), (sliceL 80 3584 256 sp_C_6_Bp_0, sliceL 80 3584 256 sp_C_6_Bm_0)].map fun pm => laneInt 80 pm.1 pm.2 t).sum : ℝ) := by change (laneInt 80 z_C_14_bp_0 z_C_14_bm_0 t : ℝ) = _; rw [z_C_14_bp_0_eq, z_C_14_bm_0_eq]; exact_mod_cast hsl
    rw [heq]; simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, Int.cast_add, laneInt_sliceL 80 3584 256 _ _ t _ht, show 3584 + t = j - 2048 by omega, sp_C_2_BpFn, sp_C_2_BmFn, sp_C_3_BpFn, sp_C_3_BmFn, sp_C_4_BpFn, sp_C_4_BmFn, sp_C_5_BpFn, sp_C_5_BmFn, sp_C_6_BpFn, sp_C_6_BmFn]; norm_num; ring
  | 1 =>
    have hsl := sum_list_laneInt (W := 80) (B := 74) (by omega) [(sliceL 80 3584 256 sp_C_2_Bp_1, sliceL 80 3584 256 sp_C_2_Bm_1), (sliceL 80 3584 256 sp_C_3_Bp_1, sliceL 80 3584 256 sp_C_3_Bm_1), (sliceL 80 3584 256 sp_C_4_Bp_1, sliceL 80 3584 256 sp_C_4_Bm_1), (sliceL 80 3584 256 sp_C_5_Bp_1, sliceL 80 3584 256 sp_C_5_Bm_1), (sliceL 80 3584 256 sp_C_6_Bp_1, sliceL 80 3584 256 sp_C_6_Bm_1)] (by norm_num) (fun pm hpm => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hpm
      rcases hpm with rfl | rfl | rfl | rfl | rfl
      · exact fun m => ⟨lane_sliceL_lt (fun k _ => (sp_C_2_B_bd 1 _).1) m, lane_sliceL_lt (fun k _ => (sp_C_2_B_bd 1 _).2) m⟩
      · exact fun m => ⟨lane_sliceL_lt (fun k _ => (sp_C_3_B_bd 1 _).1) m, lane_sliceL_lt (fun k _ => (sp_C_3_B_bd 1 _).2) m⟩
      · exact fun m => ⟨lane_sliceL_lt (fun k _ => (sp_C_4_B_bd 1 _).1) m, lane_sliceL_lt (fun k _ => (sp_C_4_B_bd 1 _).2) m⟩
      · exact fun m => ⟨lane_sliceL_lt (fun k _ => (sp_C_5_B_bd 1 _).1) m, lane_sliceL_lt (fun k _ => (sp_C_5_B_bd 1 _).2) m⟩
      · exact fun m => ⟨lane_sliceL_lt (fun k _ => (sp_C_6_B_bd 1 _).1) m, lane_sliceL_lt (fun k _ => (sp_C_6_B_bd 1 _).2) m⟩) t
    have heq : (laneInt 80 (zone_C_14_bs.getD 1 (0, 0)).1 (zone_C_14_bs.getD 1 (0, 0)).2 t : ℝ) = (([(sliceL 80 3584 256 sp_C_2_Bp_1, sliceL 80 3584 256 sp_C_2_Bm_1), (sliceL 80 3584 256 sp_C_3_Bp_1, sliceL 80 3584 256 sp_C_3_Bm_1), (sliceL 80 3584 256 sp_C_4_Bp_1, sliceL 80 3584 256 sp_C_4_Bm_1), (sliceL 80 3584 256 sp_C_5_Bp_1, sliceL 80 3584 256 sp_C_5_Bm_1), (sliceL 80 3584 256 sp_C_6_Bp_1, sliceL 80 3584 256 sp_C_6_Bm_1)].map fun pm => laneInt 80 pm.1 pm.2 t).sum : ℝ) := by change (laneInt 80 z_C_14_bp_1 z_C_14_bm_1 t : ℝ) = _; rw [z_C_14_bp_1_eq, z_C_14_bm_1_eq]; exact_mod_cast hsl
    rw [heq]; simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, Int.cast_add, laneInt_sliceL 80 3584 256 _ _ t _ht, show 3584 + t = j - 2048 by omega, sp_C_2_BpFn, sp_C_2_BmFn, sp_C_3_BpFn, sp_C_3_BmFn, sp_C_4_BpFn, sp_C_4_BmFn, sp_C_5_BpFn, sp_C_5_BmFn, sp_C_6_BpFn, sp_C_6_BmFn]; norm_num; ring
  | 2 =>
    have hsl := sum_list_laneInt (W := 80) (B := 74) (by omega) [(sliceL 80 3584 256 sp_C_2_Bp_2, sliceL 80 3584 256 sp_C_2_Bm_2), (sliceL 80 3584 256 sp_C_3_Bp_2, sliceL 80 3584 256 sp_C_3_Bm_2), (sliceL 80 3584 256 sp_C_4_Bp_2, sliceL 80 3584 256 sp_C_4_Bm_2), (sliceL 80 3584 256 sp_C_5_Bp_2, sliceL 80 3584 256 sp_C_5_Bm_2), (sliceL 80 3584 256 sp_C_6_Bp_2, sliceL 80 3584 256 sp_C_6_Bm_2)] (by norm_num) (fun pm hpm => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hpm
      rcases hpm with rfl | rfl | rfl | rfl | rfl
      · exact fun m => ⟨lane_sliceL_lt (fun k _ => (sp_C_2_B_bd 2 _).1) m, lane_sliceL_lt (fun k _ => (sp_C_2_B_bd 2 _).2) m⟩
      · exact fun m => ⟨lane_sliceL_lt (fun k _ => (sp_C_3_B_bd 2 _).1) m, lane_sliceL_lt (fun k _ => (sp_C_3_B_bd 2 _).2) m⟩
      · exact fun m => ⟨lane_sliceL_lt (fun k _ => (sp_C_4_B_bd 2 _).1) m, lane_sliceL_lt (fun k _ => (sp_C_4_B_bd 2 _).2) m⟩
      · exact fun m => ⟨lane_sliceL_lt (fun k _ => (sp_C_5_B_bd 2 _).1) m, lane_sliceL_lt (fun k _ => (sp_C_5_B_bd 2 _).2) m⟩
      · exact fun m => ⟨lane_sliceL_lt (fun k _ => (sp_C_6_B_bd 2 _).1) m, lane_sliceL_lt (fun k _ => (sp_C_6_B_bd 2 _).2) m⟩) t
    have heq : (laneInt 80 (zone_C_14_bs.getD 2 (0, 0)).1 (zone_C_14_bs.getD 2 (0, 0)).2 t : ℝ) = (([(sliceL 80 3584 256 sp_C_2_Bp_2, sliceL 80 3584 256 sp_C_2_Bm_2), (sliceL 80 3584 256 sp_C_3_Bp_2, sliceL 80 3584 256 sp_C_3_Bm_2), (sliceL 80 3584 256 sp_C_4_Bp_2, sliceL 80 3584 256 sp_C_4_Bm_2), (sliceL 80 3584 256 sp_C_5_Bp_2, sliceL 80 3584 256 sp_C_5_Bm_2), (sliceL 80 3584 256 sp_C_6_Bp_2, sliceL 80 3584 256 sp_C_6_Bm_2)].map fun pm => laneInt 80 pm.1 pm.2 t).sum : ℝ) := by change (laneInt 80 z_C_14_bp_2 z_C_14_bm_2 t : ℝ) = _; rw [z_C_14_bp_2_eq, z_C_14_bm_2_eq]; exact_mod_cast hsl
    rw [heq]; simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, Int.cast_add, laneInt_sliceL 80 3584 256 _ _ t _ht, show 3584 + t = j - 2048 by omega, sp_C_2_BpFn, sp_C_2_BmFn, sp_C_3_BpFn, sp_C_3_BmFn, sp_C_4_BpFn, sp_C_4_BmFn, sp_C_5_BpFn, sp_C_5_BmFn, sp_C_6_BpFn, sp_C_6_BmFn]; norm_num; ring
  | 3 =>
    have hsl := sum_list_laneInt (W := 80) (B := 74) (by omega) [(sliceL 80 3584 256 sp_C_2_Bp_3, sliceL 80 3584 256 sp_C_2_Bm_3), (sliceL 80 3584 256 sp_C_3_Bp_3, sliceL 80 3584 256 sp_C_3_Bm_3), (sliceL 80 3584 256 sp_C_4_Bp_3, sliceL 80 3584 256 sp_C_4_Bm_3), (sliceL 80 3584 256 sp_C_5_Bp_3, sliceL 80 3584 256 sp_C_5_Bm_3), (sliceL 80 3584 256 sp_C_6_Bp_3, sliceL 80 3584 256 sp_C_6_Bm_3)] (by norm_num) (fun pm hpm => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hpm
      rcases hpm with rfl | rfl | rfl | rfl | rfl
      · exact fun m => ⟨lane_sliceL_lt (fun k _ => (sp_C_2_B_bd 3 _).1) m, lane_sliceL_lt (fun k _ => (sp_C_2_B_bd 3 _).2) m⟩
      · exact fun m => ⟨lane_sliceL_lt (fun k _ => (sp_C_3_B_bd 3 _).1) m, lane_sliceL_lt (fun k _ => (sp_C_3_B_bd 3 _).2) m⟩
      · exact fun m => ⟨lane_sliceL_lt (fun k _ => (sp_C_4_B_bd 3 _).1) m, lane_sliceL_lt (fun k _ => (sp_C_4_B_bd 3 _).2) m⟩
      · exact fun m => ⟨lane_sliceL_lt (fun k _ => (sp_C_5_B_bd 3 _).1) m, lane_sliceL_lt (fun k _ => (sp_C_5_B_bd 3 _).2) m⟩
      · exact fun m => ⟨lane_sliceL_lt (fun k _ => (sp_C_6_B_bd 3 _).1) m, lane_sliceL_lt (fun k _ => (sp_C_6_B_bd 3 _).2) m⟩) t
    have heq : (laneInt 80 (zone_C_14_bs.getD 3 (0, 0)).1 (zone_C_14_bs.getD 3 (0, 0)).2 t : ℝ) = (([(sliceL 80 3584 256 sp_C_2_Bp_3, sliceL 80 3584 256 sp_C_2_Bm_3), (sliceL 80 3584 256 sp_C_3_Bp_3, sliceL 80 3584 256 sp_C_3_Bm_3), (sliceL 80 3584 256 sp_C_4_Bp_3, sliceL 80 3584 256 sp_C_4_Bm_3), (sliceL 80 3584 256 sp_C_5_Bp_3, sliceL 80 3584 256 sp_C_5_Bm_3), (sliceL 80 3584 256 sp_C_6_Bp_3, sliceL 80 3584 256 sp_C_6_Bm_3)].map fun pm => laneInt 80 pm.1 pm.2 t).sum : ℝ) := by change (laneInt 80 z_C_14_bp_3 z_C_14_bm_3 t : ℝ) = _; rw [z_C_14_bp_3_eq, z_C_14_bm_3_eq]; exact_mod_cast hsl
    rw [heq]; simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, Int.cast_add, laneInt_sliceL 80 3584 256 _ _ t _ht, show 3584 + t = j - 2048 by omega, sp_C_2_BpFn, sp_C_2_BmFn, sp_C_3_BpFn, sp_C_3_BmFn, sp_C_4_BpFn, sp_C_4_BmFn, sp_C_5_BpFn, sp_C_5_BmFn, sp_C_6_BpFn, sp_C_6_BmFn]; norm_num; ring
  | 4 =>
    have hsl := sum_list_laneInt (W := 80) (B := 74) (by omega) [(sliceL 80 3584 256 sp_C_2_Bp_4, sliceL 80 3584 256 sp_C_2_Bm_4), (sliceL 80 3584 256 sp_C_3_Bp_4, sliceL 80 3584 256 sp_C_3_Bm_4), (sliceL 80 3584 256 sp_C_4_Bp_4, sliceL 80 3584 256 sp_C_4_Bm_4), (sliceL 80 3584 256 sp_C_5_Bp_4, sliceL 80 3584 256 sp_C_5_Bm_4), (sliceL 80 3584 256 sp_C_6_Bp_4, sliceL 80 3584 256 sp_C_6_Bm_4)] (by norm_num) (fun pm hpm => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hpm
      rcases hpm with rfl | rfl | rfl | rfl | rfl
      · exact fun m => ⟨lane_sliceL_lt (fun k _ => (sp_C_2_B_bd 4 _).1) m, lane_sliceL_lt (fun k _ => (sp_C_2_B_bd 4 _).2) m⟩
      · exact fun m => ⟨lane_sliceL_lt (fun k _ => (sp_C_3_B_bd 4 _).1) m, lane_sliceL_lt (fun k _ => (sp_C_3_B_bd 4 _).2) m⟩
      · exact fun m => ⟨lane_sliceL_lt (fun k _ => (sp_C_4_B_bd 4 _).1) m, lane_sliceL_lt (fun k _ => (sp_C_4_B_bd 4 _).2) m⟩
      · exact fun m => ⟨lane_sliceL_lt (fun k _ => (sp_C_5_B_bd 4 _).1) m, lane_sliceL_lt (fun k _ => (sp_C_5_B_bd 4 _).2) m⟩
      · exact fun m => ⟨lane_sliceL_lt (fun k _ => (sp_C_6_B_bd 4 _).1) m, lane_sliceL_lt (fun k _ => (sp_C_6_B_bd 4 _).2) m⟩) t
    have heq : (laneInt 80 (zone_C_14_bs.getD 4 (0, 0)).1 (zone_C_14_bs.getD 4 (0, 0)).2 t : ℝ) = (([(sliceL 80 3584 256 sp_C_2_Bp_4, sliceL 80 3584 256 sp_C_2_Bm_4), (sliceL 80 3584 256 sp_C_3_Bp_4, sliceL 80 3584 256 sp_C_3_Bm_4), (sliceL 80 3584 256 sp_C_4_Bp_4, sliceL 80 3584 256 sp_C_4_Bm_4), (sliceL 80 3584 256 sp_C_5_Bp_4, sliceL 80 3584 256 sp_C_5_Bm_4), (sliceL 80 3584 256 sp_C_6_Bp_4, sliceL 80 3584 256 sp_C_6_Bm_4)].map fun pm => laneInt 80 pm.1 pm.2 t).sum : ℝ) := by change (laneInt 80 z_C_14_bp_4 z_C_14_bm_4 t : ℝ) = _; rw [z_C_14_bp_4_eq, z_C_14_bm_4_eq]; exact_mod_cast hsl
    rw [heq]; simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, Int.cast_add, laneInt_sliceL 80 3584 256 _ _ t _ht, show 3584 + t = j - 2048 by omega, sp_C_2_BpFn, sp_C_2_BmFn, sp_C_3_BpFn, sp_C_3_BmFn, sp_C_4_BpFn, sp_C_4_BmFn, sp_C_5_BpFn, sp_C_5_BmFn, sp_C_6_BpFn, sp_C_6_BmFn]; norm_num; ring
  | 5 =>
    have hsl := sum_list_laneInt (W := 80) (B := 74) (by omega) [(sliceL 80 3584 256 sp_C_2_Bp_5, sliceL 80 3584 256 sp_C_2_Bm_5), (sliceL 80 3584 256 sp_C_3_Bp_5, sliceL 80 3584 256 sp_C_3_Bm_5), (sliceL 80 3584 256 sp_C_4_Bp_5, sliceL 80 3584 256 sp_C_4_Bm_5), (sliceL 80 3584 256 sp_C_5_Bp_5, sliceL 80 3584 256 sp_C_5_Bm_5), (sliceL 80 3584 256 sp_C_6_Bp_5, sliceL 80 3584 256 sp_C_6_Bm_5)] (by norm_num) (fun pm hpm => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hpm
      rcases hpm with rfl | rfl | rfl | rfl | rfl
      · exact fun m => ⟨lane_sliceL_lt (fun k _ => (sp_C_2_B_bd 5 _).1) m, lane_sliceL_lt (fun k _ => (sp_C_2_B_bd 5 _).2) m⟩
      · exact fun m => ⟨lane_sliceL_lt (fun k _ => (sp_C_3_B_bd 5 _).1) m, lane_sliceL_lt (fun k _ => (sp_C_3_B_bd 5 _).2) m⟩
      · exact fun m => ⟨lane_sliceL_lt (fun k _ => (sp_C_4_B_bd 5 _).1) m, lane_sliceL_lt (fun k _ => (sp_C_4_B_bd 5 _).2) m⟩
      · exact fun m => ⟨lane_sliceL_lt (fun k _ => (sp_C_5_B_bd 5 _).1) m, lane_sliceL_lt (fun k _ => (sp_C_5_B_bd 5 _).2) m⟩
      · exact fun m => ⟨lane_sliceL_lt (fun k _ => (sp_C_6_B_bd 5 _).1) m, lane_sliceL_lt (fun k _ => (sp_C_6_B_bd 5 _).2) m⟩) t
    have heq : (laneInt 80 (zone_C_14_bs.getD 5 (0, 0)).1 (zone_C_14_bs.getD 5 (0, 0)).2 t : ℝ) = (([(sliceL 80 3584 256 sp_C_2_Bp_5, sliceL 80 3584 256 sp_C_2_Bm_5), (sliceL 80 3584 256 sp_C_3_Bp_5, sliceL 80 3584 256 sp_C_3_Bm_5), (sliceL 80 3584 256 sp_C_4_Bp_5, sliceL 80 3584 256 sp_C_4_Bm_5), (sliceL 80 3584 256 sp_C_5_Bp_5, sliceL 80 3584 256 sp_C_5_Bm_5), (sliceL 80 3584 256 sp_C_6_Bp_5, sliceL 80 3584 256 sp_C_6_Bm_5)].map fun pm => laneInt 80 pm.1 pm.2 t).sum : ℝ) := by change (laneInt 80 z_C_14_bp_5 z_C_14_bm_5 t : ℝ) = _; rw [z_C_14_bp_5_eq, z_C_14_bm_5_eq]; exact_mod_cast hsl
    rw [heq]; simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, Int.cast_add, laneInt_sliceL 80 3584 256 _ _ t _ht, show 3584 + t = j - 2048 by omega, sp_C_2_BpFn, sp_C_2_BmFn, sp_C_3_BpFn, sp_C_3_BmFn, sp_C_4_BpFn, sp_C_4_BmFn, sp_C_5_BpFn, sp_C_5_BmFn, sp_C_6_BpFn, sp_C_6_BmFn]; norm_num; ring
  | 6 =>
    have hsl := sum_list_laneInt (W := 80) (B := 74) (by omega) [(sliceL 80 3584 256 sp_C_2_Bp_6, sliceL 80 3584 256 sp_C_2_Bm_6), (sliceL 80 3584 256 sp_C_3_Bp_6, sliceL 80 3584 256 sp_C_3_Bm_6), (sliceL 80 3584 256 sp_C_4_Bp_6, sliceL 80 3584 256 sp_C_4_Bm_6), (sliceL 80 3584 256 sp_C_5_Bp_6, sliceL 80 3584 256 sp_C_5_Bm_6), (sliceL 80 3584 256 sp_C_6_Bp_6, sliceL 80 3584 256 sp_C_6_Bm_6)] (by norm_num) (fun pm hpm => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hpm
      rcases hpm with rfl | rfl | rfl | rfl | rfl
      · exact fun m => ⟨lane_sliceL_lt (fun k _ => (sp_C_2_B_bd 6 _).1) m, lane_sliceL_lt (fun k _ => (sp_C_2_B_bd 6 _).2) m⟩
      · exact fun m => ⟨lane_sliceL_lt (fun k _ => (sp_C_3_B_bd 6 _).1) m, lane_sliceL_lt (fun k _ => (sp_C_3_B_bd 6 _).2) m⟩
      · exact fun m => ⟨lane_sliceL_lt (fun k _ => (sp_C_4_B_bd 6 _).1) m, lane_sliceL_lt (fun k _ => (sp_C_4_B_bd 6 _).2) m⟩
      · exact fun m => ⟨lane_sliceL_lt (fun k _ => (sp_C_5_B_bd 6 _).1) m, lane_sliceL_lt (fun k _ => (sp_C_5_B_bd 6 _).2) m⟩
      · exact fun m => ⟨lane_sliceL_lt (fun k _ => (sp_C_6_B_bd 6 _).1) m, lane_sliceL_lt (fun k _ => (sp_C_6_B_bd 6 _).2) m⟩) t
    have heq : (laneInt 80 (zone_C_14_bs.getD 6 (0, 0)).1 (zone_C_14_bs.getD 6 (0, 0)).2 t : ℝ) = (([(sliceL 80 3584 256 sp_C_2_Bp_6, sliceL 80 3584 256 sp_C_2_Bm_6), (sliceL 80 3584 256 sp_C_3_Bp_6, sliceL 80 3584 256 sp_C_3_Bm_6), (sliceL 80 3584 256 sp_C_4_Bp_6, sliceL 80 3584 256 sp_C_4_Bm_6), (sliceL 80 3584 256 sp_C_5_Bp_6, sliceL 80 3584 256 sp_C_5_Bm_6), (sliceL 80 3584 256 sp_C_6_Bp_6, sliceL 80 3584 256 sp_C_6_Bm_6)].map fun pm => laneInt 80 pm.1 pm.2 t).sum : ℝ) := by change (laneInt 80 z_C_14_bp_6 z_C_14_bm_6 t : ℝ) = _; rw [z_C_14_bp_6_eq, z_C_14_bm_6_eq]; exact_mod_cast hsl
    rw [heq]; simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, Int.cast_add, laneInt_sliceL 80 3584 256 _ _ t _ht, show 3584 + t = j - 2048 by omega, sp_C_2_BpFn, sp_C_2_BmFn, sp_C_3_BpFn, sp_C_3_BmFn, sp_C_4_BpFn, sp_C_4_BmFn, sp_C_5_BpFn, sp_C_5_BmFn, sp_C_6_BpFn, sp_C_6_BmFn]; norm_num; ring
  | 7 =>
    have hsl := sum_list_laneInt (W := 80) (B := 74) (by omega) [(sliceL 80 3584 256 sp_C_2_Bp_7, sliceL 80 3584 256 sp_C_2_Bm_7), (sliceL 80 3584 256 sp_C_3_Bp_7, sliceL 80 3584 256 sp_C_3_Bm_7), (sliceL 80 3584 256 sp_C_4_Bp_7, sliceL 80 3584 256 sp_C_4_Bm_7), (sliceL 80 3584 256 sp_C_5_Bp_7, sliceL 80 3584 256 sp_C_5_Bm_7), (sliceL 80 3584 256 sp_C_6_Bp_7, sliceL 80 3584 256 sp_C_6_Bm_7)] (by norm_num) (fun pm hpm => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hpm
      rcases hpm with rfl | rfl | rfl | rfl | rfl
      · exact fun m => ⟨lane_sliceL_lt (fun k _ => (sp_C_2_B_bd 7 _).1) m, lane_sliceL_lt (fun k _ => (sp_C_2_B_bd 7 _).2) m⟩
      · exact fun m => ⟨lane_sliceL_lt (fun k _ => (sp_C_3_B_bd 7 _).1) m, lane_sliceL_lt (fun k _ => (sp_C_3_B_bd 7 _).2) m⟩
      · exact fun m => ⟨lane_sliceL_lt (fun k _ => (sp_C_4_B_bd 7 _).1) m, lane_sliceL_lt (fun k _ => (sp_C_4_B_bd 7 _).2) m⟩
      · exact fun m => ⟨lane_sliceL_lt (fun k _ => (sp_C_5_B_bd 7 _).1) m, lane_sliceL_lt (fun k _ => (sp_C_5_B_bd 7 _).2) m⟩
      · exact fun m => ⟨lane_sliceL_lt (fun k _ => (sp_C_6_B_bd 7 _).1) m, lane_sliceL_lt (fun k _ => (sp_C_6_B_bd 7 _).2) m⟩) t
    have heq : (laneInt 80 (zone_C_14_bs.getD 7 (0, 0)).1 (zone_C_14_bs.getD 7 (0, 0)).2 t : ℝ) = (([(sliceL 80 3584 256 sp_C_2_Bp_7, sliceL 80 3584 256 sp_C_2_Bm_7), (sliceL 80 3584 256 sp_C_3_Bp_7, sliceL 80 3584 256 sp_C_3_Bm_7), (sliceL 80 3584 256 sp_C_4_Bp_7, sliceL 80 3584 256 sp_C_4_Bm_7), (sliceL 80 3584 256 sp_C_5_Bp_7, sliceL 80 3584 256 sp_C_5_Bm_7), (sliceL 80 3584 256 sp_C_6_Bp_7, sliceL 80 3584 256 sp_C_6_Bm_7)].map fun pm => laneInt 80 pm.1 pm.2 t).sum : ℝ) := by change (laneInt 80 z_C_14_bp_7 z_C_14_bm_7 t : ℝ) = _; rw [z_C_14_bp_7_eq, z_C_14_bm_7_eq]; exact_mod_cast hsl
    rw [heq]; simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, Int.cast_add, laneInt_sliceL 80 3584 256 _ _ t _ht, show 3584 + t = j - 2048 by omega, sp_C_2_BpFn, sp_C_2_BmFn, sp_C_3_BpFn, sp_C_3_BmFn, sp_C_4_BpFn, sp_C_4_BmFn, sp_C_5_BpFn, sp_C_5_BmFn, sp_C_6_BpFn, sp_C_6_BmFn]; norm_num; ring
  | 8 =>
    have hsl := sum_list_laneInt (W := 80) (B := 74) (by omega) [(sliceL 80 3584 256 sp_C_2_Bp_8, sliceL 80 3584 256 sp_C_2_Bm_8), (sliceL 80 3584 256 sp_C_3_Bp_8, sliceL 80 3584 256 sp_C_3_Bm_8), (sliceL 80 3584 256 sp_C_4_Bp_8, sliceL 80 3584 256 sp_C_4_Bm_8), (sliceL 80 3584 256 sp_C_5_Bp_8, sliceL 80 3584 256 sp_C_5_Bm_8), (sliceL 80 3584 256 sp_C_6_Bp_8, sliceL 80 3584 256 sp_C_6_Bm_8)] (by norm_num) (fun pm hpm => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hpm
      rcases hpm with rfl | rfl | rfl | rfl | rfl
      · exact fun m => ⟨lane_sliceL_lt (fun k _ => (sp_C_2_B_bd 8 _).1) m, lane_sliceL_lt (fun k _ => (sp_C_2_B_bd 8 _).2) m⟩
      · exact fun m => ⟨lane_sliceL_lt (fun k _ => (sp_C_3_B_bd 8 _).1) m, lane_sliceL_lt (fun k _ => (sp_C_3_B_bd 8 _).2) m⟩
      · exact fun m => ⟨lane_sliceL_lt (fun k _ => (sp_C_4_B_bd 8 _).1) m, lane_sliceL_lt (fun k _ => (sp_C_4_B_bd 8 _).2) m⟩
      · exact fun m => ⟨lane_sliceL_lt (fun k _ => (sp_C_5_B_bd 8 _).1) m, lane_sliceL_lt (fun k _ => (sp_C_5_B_bd 8 _).2) m⟩
      · exact fun m => ⟨lane_sliceL_lt (fun k _ => (sp_C_6_B_bd 8 _).1) m, lane_sliceL_lt (fun k _ => (sp_C_6_B_bd 8 _).2) m⟩) t
    have heq : (laneInt 80 (zone_C_14_bs.getD 8 (0, 0)).1 (zone_C_14_bs.getD 8 (0, 0)).2 t : ℝ) = (([(sliceL 80 3584 256 sp_C_2_Bp_8, sliceL 80 3584 256 sp_C_2_Bm_8), (sliceL 80 3584 256 sp_C_3_Bp_8, sliceL 80 3584 256 sp_C_3_Bm_8), (sliceL 80 3584 256 sp_C_4_Bp_8, sliceL 80 3584 256 sp_C_4_Bm_8), (sliceL 80 3584 256 sp_C_5_Bp_8, sliceL 80 3584 256 sp_C_5_Bm_8), (sliceL 80 3584 256 sp_C_6_Bp_8, sliceL 80 3584 256 sp_C_6_Bm_8)].map fun pm => laneInt 80 pm.1 pm.2 t).sum : ℝ) := by change (laneInt 80 z_C_14_bp_8 z_C_14_bm_8 t : ℝ) = _; rw [z_C_14_bp_8_eq, z_C_14_bm_8_eq]; exact_mod_cast hsl
    rw [heq]; simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, Int.cast_add, laneInt_sliceL 80 3584 256 _ _ t _ht, show 3584 + t = j - 2048 by omega, sp_C_2_BpFn, sp_C_2_BmFn, sp_C_3_BpFn, sp_C_3_BmFn, sp_C_4_BpFn, sp_C_4_BmFn, sp_C_5_BpFn, sp_C_5_BmFn, sp_C_6_BpFn, sp_C_6_BmFn]; norm_num; ring
  | 9 =>
    have hsl := sum_list_laneInt (W := 80) (B := 74) (by omega) [(sliceL 80 3584 256 sp_C_2_Bp_9, sliceL 80 3584 256 sp_C_2_Bm_9), (sliceL 80 3584 256 sp_C_3_Bp_9, sliceL 80 3584 256 sp_C_3_Bm_9), (sliceL 80 3584 256 sp_C_4_Bp_9, sliceL 80 3584 256 sp_C_4_Bm_9), (sliceL 80 3584 256 sp_C_5_Bp_9, sliceL 80 3584 256 sp_C_5_Bm_9), (sliceL 80 3584 256 sp_C_6_Bp_9, sliceL 80 3584 256 sp_C_6_Bm_9)] (by norm_num) (fun pm hpm => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hpm
      rcases hpm with rfl | rfl | rfl | rfl | rfl
      · exact fun m => ⟨lane_sliceL_lt (fun k _ => (sp_C_2_B_bd 9 _).1) m, lane_sliceL_lt (fun k _ => (sp_C_2_B_bd 9 _).2) m⟩
      · exact fun m => ⟨lane_sliceL_lt (fun k _ => (sp_C_3_B_bd 9 _).1) m, lane_sliceL_lt (fun k _ => (sp_C_3_B_bd 9 _).2) m⟩
      · exact fun m => ⟨lane_sliceL_lt (fun k _ => (sp_C_4_B_bd 9 _).1) m, lane_sliceL_lt (fun k _ => (sp_C_4_B_bd 9 _).2) m⟩
      · exact fun m => ⟨lane_sliceL_lt (fun k _ => (sp_C_5_B_bd 9 _).1) m, lane_sliceL_lt (fun k _ => (sp_C_5_B_bd 9 _).2) m⟩
      · exact fun m => ⟨lane_sliceL_lt (fun k _ => (sp_C_6_B_bd 9 _).1) m, lane_sliceL_lt (fun k _ => (sp_C_6_B_bd 9 _).2) m⟩) t
    have heq : (laneInt 80 (zone_C_14_bs.getD 9 (0, 0)).1 (zone_C_14_bs.getD 9 (0, 0)).2 t : ℝ) = (([(sliceL 80 3584 256 sp_C_2_Bp_9, sliceL 80 3584 256 sp_C_2_Bm_9), (sliceL 80 3584 256 sp_C_3_Bp_9, sliceL 80 3584 256 sp_C_3_Bm_9), (sliceL 80 3584 256 sp_C_4_Bp_9, sliceL 80 3584 256 sp_C_4_Bm_9), (sliceL 80 3584 256 sp_C_5_Bp_9, sliceL 80 3584 256 sp_C_5_Bm_9), (sliceL 80 3584 256 sp_C_6_Bp_9, sliceL 80 3584 256 sp_C_6_Bm_9)].map fun pm => laneInt 80 pm.1 pm.2 t).sum : ℝ) := by change (laneInt 80 z_C_14_bp_9 z_C_14_bm_9 t : ℝ) = _; rw [z_C_14_bp_9_eq, z_C_14_bm_9_eq]; exact_mod_cast hsl
    rw [heq]; simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, Int.cast_add, laneInt_sliceL 80 3584 256 _ _ t _ht, show 3584 + t = j - 2048 by omega, sp_C_2_BpFn, sp_C_2_BmFn, sp_C_3_BpFn, sp_C_3_BmFn, sp_C_4_BpFn, sp_C_4_BmFn, sp_C_5_BpFn, sp_C_5_BmFn, sp_C_6_BpFn, sp_C_6_BmFn]; norm_num; ring
  | 10 =>
    have hsl := sum_list_laneInt (W := 80) (B := 74) (by omega) [(sliceL 80 3584 256 sp_C_3_Bp_10, sliceL 80 3584 256 sp_C_3_Bm_10), (sliceL 80 3584 256 sp_C_4_Bp_10, sliceL 80 3584 256 sp_C_4_Bm_10), (sliceL 80 3584 256 sp_C_5_Bp_10, sliceL 80 3584 256 sp_C_5_Bm_10), (sliceL 80 3584 256 sp_C_6_Bp_10, sliceL 80 3584 256 sp_C_6_Bm_10)] (by norm_num) (fun pm hpm => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hpm
      rcases hpm with rfl | rfl | rfl | rfl
      · exact fun m => ⟨lane_sliceL_lt (fun k _ => (sp_C_3_B_bd 10 _).1) m, lane_sliceL_lt (fun k _ => (sp_C_3_B_bd 10 _).2) m⟩
      · exact fun m => ⟨lane_sliceL_lt (fun k _ => (sp_C_4_B_bd 10 _).1) m, lane_sliceL_lt (fun k _ => (sp_C_4_B_bd 10 _).2) m⟩
      · exact fun m => ⟨lane_sliceL_lt (fun k _ => (sp_C_5_B_bd 10 _).1) m, lane_sliceL_lt (fun k _ => (sp_C_5_B_bd 10 _).2) m⟩
      · exact fun m => ⟨lane_sliceL_lt (fun k _ => (sp_C_6_B_bd 10 _).1) m, lane_sliceL_lt (fun k _ => (sp_C_6_B_bd 10 _).2) m⟩) t
    have heq : (laneInt 80 (zone_C_14_bs.getD 10 (0, 0)).1 (zone_C_14_bs.getD 10 (0, 0)).2 t : ℝ) = (([(sliceL 80 3584 256 sp_C_3_Bp_10, sliceL 80 3584 256 sp_C_3_Bm_10), (sliceL 80 3584 256 sp_C_4_Bp_10, sliceL 80 3584 256 sp_C_4_Bm_10), (sliceL 80 3584 256 sp_C_5_Bp_10, sliceL 80 3584 256 sp_C_5_Bm_10), (sliceL 80 3584 256 sp_C_6_Bp_10, sliceL 80 3584 256 sp_C_6_Bm_10)].map fun pm => laneInt 80 pm.1 pm.2 t).sum : ℝ) := by change (laneInt 80 z_C_14_bp_10 z_C_14_bm_10 t : ℝ) = _; rw [z_C_14_bp_10_eq, z_C_14_bm_10_eq]; exact_mod_cast hsl
    rw [heq]; simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, Int.cast_add, laneInt_sliceL 80 3584 256 _ _ t _ht, show 3584 + t = j - 2048 by omega, sp_C_3_BpFn, sp_C_3_BmFn, sp_C_4_BpFn, sp_C_4_BmFn, sp_C_5_BpFn, sp_C_5_BmFn, sp_C_6_BpFn, sp_C_6_BmFn]; norm_num; ring
  | 11 =>
    have hsl := sum_list_laneInt (W := 80) (B := 74) (by omega) [(sliceL 80 3584 256 sp_C_3_Bp_11, sliceL 80 3584 256 sp_C_3_Bm_11), (sliceL 80 3584 256 sp_C_4_Bp_11, sliceL 80 3584 256 sp_C_4_Bm_11), (sliceL 80 3584 256 sp_C_5_Bp_11, sliceL 80 3584 256 sp_C_5_Bm_11), (sliceL 80 3584 256 sp_C_6_Bp_11, sliceL 80 3584 256 sp_C_6_Bm_11)] (by norm_num) (fun pm hpm => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hpm
      rcases hpm with rfl | rfl | rfl | rfl
      · exact fun m => ⟨lane_sliceL_lt (fun k _ => (sp_C_3_B_bd 11 _).1) m, lane_sliceL_lt (fun k _ => (sp_C_3_B_bd 11 _).2) m⟩
      · exact fun m => ⟨lane_sliceL_lt (fun k _ => (sp_C_4_B_bd 11 _).1) m, lane_sliceL_lt (fun k _ => (sp_C_4_B_bd 11 _).2) m⟩
      · exact fun m => ⟨lane_sliceL_lt (fun k _ => (sp_C_5_B_bd 11 _).1) m, lane_sliceL_lt (fun k _ => (sp_C_5_B_bd 11 _).2) m⟩
      · exact fun m => ⟨lane_sliceL_lt (fun k _ => (sp_C_6_B_bd 11 _).1) m, lane_sliceL_lt (fun k _ => (sp_C_6_B_bd 11 _).2) m⟩) t
    have heq : (laneInt 80 (zone_C_14_bs.getD 11 (0, 0)).1 (zone_C_14_bs.getD 11 (0, 0)).2 t : ℝ) = (([(sliceL 80 3584 256 sp_C_3_Bp_11, sliceL 80 3584 256 sp_C_3_Bm_11), (sliceL 80 3584 256 sp_C_4_Bp_11, sliceL 80 3584 256 sp_C_4_Bm_11), (sliceL 80 3584 256 sp_C_5_Bp_11, sliceL 80 3584 256 sp_C_5_Bm_11), (sliceL 80 3584 256 sp_C_6_Bp_11, sliceL 80 3584 256 sp_C_6_Bm_11)].map fun pm => laneInt 80 pm.1 pm.2 t).sum : ℝ) := by change (laneInt 80 z_C_14_bp_11 z_C_14_bm_11 t : ℝ) = _; rw [z_C_14_bp_11_eq, z_C_14_bm_11_eq]; exact_mod_cast hsl
    rw [heq]; simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, Int.cast_add, laneInt_sliceL 80 3584 256 _ _ t _ht, show 3584 + t = j - 2048 by omega, sp_C_3_BpFn, sp_C_3_BmFn, sp_C_4_BpFn, sp_C_4_BmFn, sp_C_5_BpFn, sp_C_5_BmFn, sp_C_6_BpFn, sp_C_6_BmFn]; norm_num; ring
  | 12 =>
    have hsl := sum_list_laneInt (W := 80) (B := 74) (by omega) [(sliceL 80 3584 256 sp_C_4_Bp_12, sliceL 80 3584 256 sp_C_4_Bm_12), (sliceL 80 3584 256 sp_C_5_Bp_12, sliceL 80 3584 256 sp_C_5_Bm_12), (sliceL 80 3584 256 sp_C_6_Bp_12, sliceL 80 3584 256 sp_C_6_Bm_12)] (by norm_num) (fun pm hpm => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hpm
      rcases hpm with rfl | rfl | rfl
      · exact fun m => ⟨lane_sliceL_lt (fun k _ => (sp_C_4_B_bd 12 _).1) m, lane_sliceL_lt (fun k _ => (sp_C_4_B_bd 12 _).2) m⟩
      · exact fun m => ⟨lane_sliceL_lt (fun k _ => (sp_C_5_B_bd 12 _).1) m, lane_sliceL_lt (fun k _ => (sp_C_5_B_bd 12 _).2) m⟩
      · exact fun m => ⟨lane_sliceL_lt (fun k _ => (sp_C_6_B_bd 12 _).1) m, lane_sliceL_lt (fun k _ => (sp_C_6_B_bd 12 _).2) m⟩) t
    have heq : (laneInt 80 (zone_C_14_bs.getD 12 (0, 0)).1 (zone_C_14_bs.getD 12 (0, 0)).2 t : ℝ) = (([(sliceL 80 3584 256 sp_C_4_Bp_12, sliceL 80 3584 256 sp_C_4_Bm_12), (sliceL 80 3584 256 sp_C_5_Bp_12, sliceL 80 3584 256 sp_C_5_Bm_12), (sliceL 80 3584 256 sp_C_6_Bp_12, sliceL 80 3584 256 sp_C_6_Bm_12)].map fun pm => laneInt 80 pm.1 pm.2 t).sum : ℝ) := by change (laneInt 80 z_C_14_bp_12 z_C_14_bm_12 t : ℝ) = _; rw [z_C_14_bp_12_eq, z_C_14_bm_12_eq]; exact_mod_cast hsl
    rw [heq]; simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, Int.cast_add, laneInt_sliceL 80 3584 256 _ _ t _ht, show 3584 + t = j - 2048 by omega, sp_C_4_BpFn, sp_C_4_BmFn, sp_C_5_BpFn, sp_C_5_BmFn, sp_C_6_BpFn, sp_C_6_BmFn]; norm_num; ring
  | 13 =>
    have hsl := sum_list_laneInt (W := 80) (B := 74) (by omega) [(sliceL 80 3584 256 sp_C_5_Bp_13, sliceL 80 3584 256 sp_C_5_Bm_13), (sliceL 80 3584 256 sp_C_6_Bp_13, sliceL 80 3584 256 sp_C_6_Bm_13)] (by norm_num) (fun pm hpm => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hpm
      rcases hpm with rfl | rfl
      · exact fun m => ⟨lane_sliceL_lt (fun k _ => (sp_C_5_B_bd 13 _).1) m, lane_sliceL_lt (fun k _ => (sp_C_5_B_bd 13 _).2) m⟩
      · exact fun m => ⟨lane_sliceL_lt (fun k _ => (sp_C_6_B_bd 13 _).1) m, lane_sliceL_lt (fun k _ => (sp_C_6_B_bd 13 _).2) m⟩) t
    have heq : (laneInt 80 (zone_C_14_bs.getD 13 (0, 0)).1 (zone_C_14_bs.getD 13 (0, 0)).2 t : ℝ) = (([(sliceL 80 3584 256 sp_C_5_Bp_13, sliceL 80 3584 256 sp_C_5_Bm_13), (sliceL 80 3584 256 sp_C_6_Bp_13, sliceL 80 3584 256 sp_C_6_Bm_13)].map fun pm => laneInt 80 pm.1 pm.2 t).sum : ℝ) := by change (laneInt 80 z_C_14_bp_13 z_C_14_bm_13 t : ℝ) = _; rw [z_C_14_bp_13_eq, z_C_14_bm_13_eq]; exact_mod_cast hsl
    rw [heq]; simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, Int.cast_add, laneInt_sliceL 80 3584 256 _ _ t _ht, show 3584 + t = j - 2048 by omega, sp_C_5_BpFn, sp_C_5_BmFn, sp_C_6_BpFn, sp_C_6_BmFn]; norm_num
  | 14 =>
    have hsl := sum_list_laneInt (W := 80) (B := 74) (by omega) [(sliceL 80 3584 256 sp_C_5_Bp_14, sliceL 80 3584 256 sp_C_5_Bm_14), (sliceL 80 3584 256 sp_C_6_Bp_14, sliceL 80 3584 256 sp_C_6_Bm_14)] (by norm_num) (fun pm hpm => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hpm
      rcases hpm with rfl | rfl
      · exact fun m => ⟨lane_sliceL_lt (fun k _ => (sp_C_5_B_bd 14 _).1) m, lane_sliceL_lt (fun k _ => (sp_C_5_B_bd 14 _).2) m⟩
      · exact fun m => ⟨lane_sliceL_lt (fun k _ => (sp_C_6_B_bd 14 _).1) m, lane_sliceL_lt (fun k _ => (sp_C_6_B_bd 14 _).2) m⟩) t
    have heq : (laneInt 80 (zone_C_14_bs.getD 14 (0, 0)).1 (zone_C_14_bs.getD 14 (0, 0)).2 t : ℝ) = (([(sliceL 80 3584 256 sp_C_5_Bp_14, sliceL 80 3584 256 sp_C_5_Bm_14), (sliceL 80 3584 256 sp_C_6_Bp_14, sliceL 80 3584 256 sp_C_6_Bm_14)].map fun pm => laneInt 80 pm.1 pm.2 t).sum : ℝ) := by change (laneInt 80 z_C_14_bp_14 z_C_14_bm_14 t : ℝ) = _; rw [z_C_14_bp_14_eq, z_C_14_bm_14_eq]; exact_mod_cast hsl
    rw [heq]; simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, Int.cast_add, laneInt_sliceL 80 3584 256 _ _ t _ht, show 3584 + t = j - 2048 by omega, sp_C_5_BpFn, sp_C_5_BmFn, sp_C_6_BpFn, sp_C_6_BmFn]; norm_num
  | _ + 15 => omega

lemma shard_C_14 : ∀ y : ℝ, (2 * (5632 : ℝ) - 1) / (2 * 32) ≤ y → y ≤ (2 * (5888 : ℝ) - 1) / (2 * 32) → 0 < gsum allTriples y := by
  refine grid_cover_pos (Q := 32) (j0 := 5632) (j1 := 5888) (by omega) (by omega) fun j hj1 hj2 u hu => ?_
  set t := j - 5632 with ht_def
  have ht : t < 256 := by omega
  push_cast
  set y := (j : ℝ) / 32 + u / (2 * 32) with hy_def
  have hy_ge : (2 * (5632 : ℝ) - 1) / (2 * 32) ≤ y := by (have hjR : (5632 : ℝ) ≤ j := by exact_mod_cast hj1); rw [abs_le] at hu; dsimp [y]; linarith only [hjR, hu.1]
  have hck := checkZoneShard_sound 80 3044684630023864376012322848952 8 256 zone_C_14_bs _ zone_C_14_fs zone_C_14_ok t ht hu
  have hsum_sp := shard_C_14_sp hj1 ht ht_def
  have hlen_bs : zone_C_14_bs.length = 14 + 1 := rfl
  push_cast at hck
  simp only [hlen_bs, List.map_map, Function.comp_def, Int.cast_sum, Int.cast_mul, apply_ite Int.cast, Int.cast_zero, show (18446744073709551616 : ℝ) = 2 ^ 64 by norm_num] at hck
  rw [zone_poly_split 14 (fun i => (laneInt 80 (zone_C_14_bs.getD i (0, 0)).1 (zone_C_14_bs.getD i (0, 0)).2 t : ℝ)) _ zone_C_14_fs t u] at hck
  have hsp_rew : ∑ i ∈ range (14 + 1), (laneInt 80 (zone_C_14_bs.getD i (0, 0)).1 (zone_C_14_bs.getD i (0, 0)).2 t : ℝ) / 2 ^ 64 * u ^ i = (∑ p ∈ range (9 + 1), (laneInt 80 (sp_C_2_BpFn p) (sp_C_2_BmFn p) (j - 2048) : ℝ) / 2 ^ 64 * u ^ p) + (∑ p ∈ range (11 + 1), (laneInt 80 (sp_C_3_BpFn p) (sp_C_3_BmFn p) (j - 2048) : ℝ) / 2 ^ 64 * u ^ p) + (∑ p ∈ range (12 + 1), (laneInt 80 (sp_C_4_BpFn p) (sp_C_4_BmFn p) (j - 2048) : ℝ) / 2 ^ 64 * u ^ p) + (∑ p ∈ range (14 + 1), (laneInt 80 (sp_C_5_BpFn p) (sp_C_5_BmFn p) (j - 2048) : ℝ) / 2 ^ 64 * u ^ p) + (∑ p ∈ range (14 + 1), (laneInt 80 (sp_C_6_BpFn p) (sp_C_6_BmFn p) (j - 2048) : ℝ) / 2 ^ 64 * u ^ p) := by
    have h1 : ∀ i ∈ range (14 + 1), (laneInt 80 (zone_C_14_bs.getD i (0, 0)).1 (zone_C_14_bs.getD i (0, 0)).2 t : ℝ) / 2 ^ 64 * u ^ i = (if i < 10 then (laneInt 80 (sp_C_2_BpFn i) (sp_C_2_BmFn i) (j - 2048) : ℝ) / 2 ^ 64 * u ^ i else 0) + (if i < 12 then (laneInt 80 (sp_C_3_BpFn i) (sp_C_3_BmFn i) (j - 2048) : ℝ) / 2 ^ 64 * u ^ i else 0) + (if i < 13 then (laneInt 80 (sp_C_4_BpFn i) (sp_C_4_BmFn i) (j - 2048) : ℝ) / 2 ^ 64 * u ^ i else 0) + (if i < 15 then (laneInt 80 (sp_C_5_BpFn i) (sp_C_5_BmFn i) (j - 2048) : ℝ) / 2 ^ 64 * u ^ i else 0) + (if i < 15 then (laneInt 80 (sp_C_6_BpFn i) (sp_C_6_BmFn i) (j - 2048) : ℝ) / 2 ^ 64 * u ^ i else 0) := fun i hi => by rw [hsum_sp i (Finset.mem_range.mp hi)]; simp only [add_div, add_mul, ite_div, zero_div, ite_mul, zero_mul]
    rw [Finset.sum_congr rfl h1]; simp only [Finset.sum_add_distrib]
    rw [sum_range_ite_lt_C (14 + 1) (9 + 1) _ (by omega), sum_range_ite_lt_C (14 + 1) (11 + 1) _ (by omega), sum_range_ite_lt_C (14 + 1) (12 + 1) _ (by omega), sum_range_ite_lt_C (14 + 1) (14 + 1) _ (by omega), sum_range_ite_lt_C (14 + 1) (14 + 1) _ (by omega)]
  have hg_eq := allTriples_eq_C y
  have hcTf := cT_ft_abs_le (y := y) (by linarith only [hy_ge])
  rw [z_C_14_tf_eq] at hck
  have htf_l : (lane 80 (sliceL 80 512 256 tf_zoneC) t : ℝ) / 2 ^ 64 - ((5327 : ℝ) / 50000000000000000000) ≤ ((1082747501 : ℝ) / 140737488355328) * gb (1 / 1024) 220 y := by
    rw [lane_sliceL 80 512 256 tf_zoneC t ht, show 512 + t = j - 5120 by omega, tf_zoneC_lane j (by omega) (by omega)]
    rw [show y = (j : ℝ) / 32 + 1 / (2 * 32) * u by dsimp [y]; ring]
    exact tail_floor_lower (Q := 32) (j := j) (jT := 7040) (by norm_num) (by norm_num) (by omega) (by positivity) (by norm_num) hu (by norm_num) (tf_half_sound _ (by omega))
  have hsp0 := sp_om_C_0 (y := y) (by linarith only [hy_ge])
  have hft0 := ft_om_C_0 (y := y) (by linarith only [hy_ge])
  have hsp1 := sp_post_C_1 (y := y) (by linarith only [hy_ge])
  have hft1 := ft_om_C_1 (y := y) (by linarith only [hy_ge])
  have hsp2 := sp_C_2_sound (j := j) (by omega) (by omega) hu; rw [← hy_def] at hsp2
  have hft2 := ft_om_C_2 (y := y) (by linarith only [hy_ge])
  have hsp3 := sp_C_3_sound (j := j) (by omega) (by omega) hu; rw [← hy_def] at hsp3
  have hft3 := ft_om_C_3 (y := y) (by linarith only [hy_ge])
  have hsp4 := sp_C_4_sound (j := j) (by omega) (by omega) hu; rw [← hy_def] at hsp4
  have hft4 := ft_om_C_4 (y := y) (by linarith only [hy_ge])
  have hsp5 := sp_C_5_sound (j := j) (by omega) (by omega) hu; rw [← hy_def] at hsp5
  have hft5 := ft_om_C_5 (y := y) (by linarith only [hy_ge])
  have hsp6 := sp_C_6_sound (j := j) (by omega) (by omega) hu; rw [← hy_def] at hsp6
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
  simp only [zone_C_14_fs, List.map_nil, List.sum_nil, add_zero] at hck
  rw [hsp_rew] at hck
  linarith only [hck, hg_eq, htf_l, (abs_le.mp hcTf).1, (abs_le.mp hsp0).1, (abs_le.mp hft0).1, (abs_le.mp hsp1).1, (abs_le.mp hft1).1, (abs_le.mp hsp2).1, (abs_le.mp hft2).1, (abs_le.mp hsp3).1, (abs_le.mp hft3).1, (abs_le.mp hsp4).1, (abs_le.mp hft4).1, (abs_le.mp hsp5).1, (abs_le.mp hft5).1, (abs_le.mp hsp6).1, (abs_le.mp hft6).1, (abs_le.mp hsp7).1, (abs_le.mp hft7).1, (abs_le.mp hsp8).1, (abs_le.mp hft8).1, (abs_le.mp hsp9).1, (abs_le.mp hft9).1, (abs_le.mp hsp10).1, (abs_le.mp hft10).1, (abs_le.mp hsp11).1, (abs_le.mp hft11).1]

private lemma shard_C_15_sp {j t : ℕ} (_hj1 : 5888 ≤ j) (_ht : t < 256) (_ht_eq : t = j - 5888) :
    ∀ i < 15, (laneInt 80 (zone_C_15_bs.getD i (0, 0)).1 (zone_C_15_bs.getD i (0, 0)).2 t : ℝ) = (if i < 10 then (laneInt 80 (sp_C_2_BpFn i) (sp_C_2_BmFn i) (j - 2048) : ℝ) else 0) + (if i < 12 then (laneInt 80 (sp_C_3_BpFn i) (sp_C_3_BmFn i) (j - 2048) : ℝ) else 0) + (if i < 13 then (laneInt 80 (sp_C_4_BpFn i) (sp_C_4_BmFn i) (j - 2048) : ℝ) else 0) + (if i < 15 then (laneInt 80 (sp_C_5_BpFn i) (sp_C_5_BmFn i) (j - 2048) : ℝ) else 0) + (if i < 15 then (laneInt 80 (sp_C_6_BpFn i) (sp_C_6_BmFn i) (j - 2048) : ℝ) else 0) := by
  intro i hi; match i with
  | 0 =>
    have hsl := sum_list_laneInt (W := 80) (B := 74) (by omega) [(sliceL 80 3840 256 sp_C_2_Bp_0, sliceL 80 3840 256 sp_C_2_Bm_0), (sliceL 80 3840 256 sp_C_3_Bp_0, sliceL 80 3840 256 sp_C_3_Bm_0), (sliceL 80 3840 256 sp_C_4_Bp_0, sliceL 80 3840 256 sp_C_4_Bm_0), (sliceL 80 3840 256 sp_C_5_Bp_0, sliceL 80 3840 256 sp_C_5_Bm_0), (sliceL 80 3840 256 sp_C_6_Bp_0, sliceL 80 3840 256 sp_C_6_Bm_0)] (by norm_num) (fun pm hpm => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hpm
      rcases hpm with rfl | rfl | rfl | rfl | rfl
      · exact fun m => ⟨lane_sliceL_lt (fun k _ => (sp_C_2_B_bd 0 _).1) m, lane_sliceL_lt (fun k _ => (sp_C_2_B_bd 0 _).2) m⟩
      · exact fun m => ⟨lane_sliceL_lt (fun k _ => (sp_C_3_B_bd 0 _).1) m, lane_sliceL_lt (fun k _ => (sp_C_3_B_bd 0 _).2) m⟩
      · exact fun m => ⟨lane_sliceL_lt (fun k _ => (sp_C_4_B_bd 0 _).1) m, lane_sliceL_lt (fun k _ => (sp_C_4_B_bd 0 _).2) m⟩
      · exact fun m => ⟨lane_sliceL_lt (fun k _ => (sp_C_5_B_bd 0 _).1) m, lane_sliceL_lt (fun k _ => (sp_C_5_B_bd 0 _).2) m⟩
      · exact fun m => ⟨lane_sliceL_lt (fun k _ => (sp_C_6_B_bd 0 _).1) m, lane_sliceL_lt (fun k _ => (sp_C_6_B_bd 0 _).2) m⟩) t
    have heq : (laneInt 80 (zone_C_15_bs.getD 0 (0, 0)).1 (zone_C_15_bs.getD 0 (0, 0)).2 t : ℝ) = (([(sliceL 80 3840 256 sp_C_2_Bp_0, sliceL 80 3840 256 sp_C_2_Bm_0), (sliceL 80 3840 256 sp_C_3_Bp_0, sliceL 80 3840 256 sp_C_3_Bm_0), (sliceL 80 3840 256 sp_C_4_Bp_0, sliceL 80 3840 256 sp_C_4_Bm_0), (sliceL 80 3840 256 sp_C_5_Bp_0, sliceL 80 3840 256 sp_C_5_Bm_0), (sliceL 80 3840 256 sp_C_6_Bp_0, sliceL 80 3840 256 sp_C_6_Bm_0)].map fun pm => laneInt 80 pm.1 pm.2 t).sum : ℝ) := by change (laneInt 80 z_C_15_bp_0 z_C_15_bm_0 t : ℝ) = _; rw [z_C_15_bp_0_eq, z_C_15_bm_0_eq]; exact_mod_cast hsl
    rw [heq]; simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, Int.cast_add, laneInt_sliceL 80 3840 256 _ _ t _ht, show 3840 + t = j - 2048 by omega, sp_C_2_BpFn, sp_C_2_BmFn, sp_C_3_BpFn, sp_C_3_BmFn, sp_C_4_BpFn, sp_C_4_BmFn, sp_C_5_BpFn, sp_C_5_BmFn, sp_C_6_BpFn, sp_C_6_BmFn]; norm_num; ring
  | 1 =>
    have hsl := sum_list_laneInt (W := 80) (B := 74) (by omega) [(sliceL 80 3840 256 sp_C_2_Bp_1, sliceL 80 3840 256 sp_C_2_Bm_1), (sliceL 80 3840 256 sp_C_3_Bp_1, sliceL 80 3840 256 sp_C_3_Bm_1), (sliceL 80 3840 256 sp_C_4_Bp_1, sliceL 80 3840 256 sp_C_4_Bm_1), (sliceL 80 3840 256 sp_C_5_Bp_1, sliceL 80 3840 256 sp_C_5_Bm_1), (sliceL 80 3840 256 sp_C_6_Bp_1, sliceL 80 3840 256 sp_C_6_Bm_1)] (by norm_num) (fun pm hpm => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hpm
      rcases hpm with rfl | rfl | rfl | rfl | rfl
      · exact fun m => ⟨lane_sliceL_lt (fun k _ => (sp_C_2_B_bd 1 _).1) m, lane_sliceL_lt (fun k _ => (sp_C_2_B_bd 1 _).2) m⟩
      · exact fun m => ⟨lane_sliceL_lt (fun k _ => (sp_C_3_B_bd 1 _).1) m, lane_sliceL_lt (fun k _ => (sp_C_3_B_bd 1 _).2) m⟩
      · exact fun m => ⟨lane_sliceL_lt (fun k _ => (sp_C_4_B_bd 1 _).1) m, lane_sliceL_lt (fun k _ => (sp_C_4_B_bd 1 _).2) m⟩
      · exact fun m => ⟨lane_sliceL_lt (fun k _ => (sp_C_5_B_bd 1 _).1) m, lane_sliceL_lt (fun k _ => (sp_C_5_B_bd 1 _).2) m⟩
      · exact fun m => ⟨lane_sliceL_lt (fun k _ => (sp_C_6_B_bd 1 _).1) m, lane_sliceL_lt (fun k _ => (sp_C_6_B_bd 1 _).2) m⟩) t
    have heq : (laneInt 80 (zone_C_15_bs.getD 1 (0, 0)).1 (zone_C_15_bs.getD 1 (0, 0)).2 t : ℝ) = (([(sliceL 80 3840 256 sp_C_2_Bp_1, sliceL 80 3840 256 sp_C_2_Bm_1), (sliceL 80 3840 256 sp_C_3_Bp_1, sliceL 80 3840 256 sp_C_3_Bm_1), (sliceL 80 3840 256 sp_C_4_Bp_1, sliceL 80 3840 256 sp_C_4_Bm_1), (sliceL 80 3840 256 sp_C_5_Bp_1, sliceL 80 3840 256 sp_C_5_Bm_1), (sliceL 80 3840 256 sp_C_6_Bp_1, sliceL 80 3840 256 sp_C_6_Bm_1)].map fun pm => laneInt 80 pm.1 pm.2 t).sum : ℝ) := by change (laneInt 80 z_C_15_bp_1 z_C_15_bm_1 t : ℝ) = _; rw [z_C_15_bp_1_eq, z_C_15_bm_1_eq]; exact_mod_cast hsl
    rw [heq]; simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, Int.cast_add, laneInt_sliceL 80 3840 256 _ _ t _ht, show 3840 + t = j - 2048 by omega, sp_C_2_BpFn, sp_C_2_BmFn, sp_C_3_BpFn, sp_C_3_BmFn, sp_C_4_BpFn, sp_C_4_BmFn, sp_C_5_BpFn, sp_C_5_BmFn, sp_C_6_BpFn, sp_C_6_BmFn]; norm_num; ring
  | 2 =>
    have hsl := sum_list_laneInt (W := 80) (B := 74) (by omega) [(sliceL 80 3840 256 sp_C_2_Bp_2, sliceL 80 3840 256 sp_C_2_Bm_2), (sliceL 80 3840 256 sp_C_3_Bp_2, sliceL 80 3840 256 sp_C_3_Bm_2), (sliceL 80 3840 256 sp_C_4_Bp_2, sliceL 80 3840 256 sp_C_4_Bm_2), (sliceL 80 3840 256 sp_C_5_Bp_2, sliceL 80 3840 256 sp_C_5_Bm_2), (sliceL 80 3840 256 sp_C_6_Bp_2, sliceL 80 3840 256 sp_C_6_Bm_2)] (by norm_num) (fun pm hpm => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hpm
      rcases hpm with rfl | rfl | rfl | rfl | rfl
      · exact fun m => ⟨lane_sliceL_lt (fun k _ => (sp_C_2_B_bd 2 _).1) m, lane_sliceL_lt (fun k _ => (sp_C_2_B_bd 2 _).2) m⟩
      · exact fun m => ⟨lane_sliceL_lt (fun k _ => (sp_C_3_B_bd 2 _).1) m, lane_sliceL_lt (fun k _ => (sp_C_3_B_bd 2 _).2) m⟩
      · exact fun m => ⟨lane_sliceL_lt (fun k _ => (sp_C_4_B_bd 2 _).1) m, lane_sliceL_lt (fun k _ => (sp_C_4_B_bd 2 _).2) m⟩
      · exact fun m => ⟨lane_sliceL_lt (fun k _ => (sp_C_5_B_bd 2 _).1) m, lane_sliceL_lt (fun k _ => (sp_C_5_B_bd 2 _).2) m⟩
      · exact fun m => ⟨lane_sliceL_lt (fun k _ => (sp_C_6_B_bd 2 _).1) m, lane_sliceL_lt (fun k _ => (sp_C_6_B_bd 2 _).2) m⟩) t
    have heq : (laneInt 80 (zone_C_15_bs.getD 2 (0, 0)).1 (zone_C_15_bs.getD 2 (0, 0)).2 t : ℝ) = (([(sliceL 80 3840 256 sp_C_2_Bp_2, sliceL 80 3840 256 sp_C_2_Bm_2), (sliceL 80 3840 256 sp_C_3_Bp_2, sliceL 80 3840 256 sp_C_3_Bm_2), (sliceL 80 3840 256 sp_C_4_Bp_2, sliceL 80 3840 256 sp_C_4_Bm_2), (sliceL 80 3840 256 sp_C_5_Bp_2, sliceL 80 3840 256 sp_C_5_Bm_2), (sliceL 80 3840 256 sp_C_6_Bp_2, sliceL 80 3840 256 sp_C_6_Bm_2)].map fun pm => laneInt 80 pm.1 pm.2 t).sum : ℝ) := by change (laneInt 80 z_C_15_bp_2 z_C_15_bm_2 t : ℝ) = _; rw [z_C_15_bp_2_eq, z_C_15_bm_2_eq]; exact_mod_cast hsl
    rw [heq]; simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, Int.cast_add, laneInt_sliceL 80 3840 256 _ _ t _ht, show 3840 + t = j - 2048 by omega, sp_C_2_BpFn, sp_C_2_BmFn, sp_C_3_BpFn, sp_C_3_BmFn, sp_C_4_BpFn, sp_C_4_BmFn, sp_C_5_BpFn, sp_C_5_BmFn, sp_C_6_BpFn, sp_C_6_BmFn]; norm_num; ring
  | 3 =>
    have hsl := sum_list_laneInt (W := 80) (B := 74) (by omega) [(sliceL 80 3840 256 sp_C_2_Bp_3, sliceL 80 3840 256 sp_C_2_Bm_3), (sliceL 80 3840 256 sp_C_3_Bp_3, sliceL 80 3840 256 sp_C_3_Bm_3), (sliceL 80 3840 256 sp_C_4_Bp_3, sliceL 80 3840 256 sp_C_4_Bm_3), (sliceL 80 3840 256 sp_C_5_Bp_3, sliceL 80 3840 256 sp_C_5_Bm_3), (sliceL 80 3840 256 sp_C_6_Bp_3, sliceL 80 3840 256 sp_C_6_Bm_3)] (by norm_num) (fun pm hpm => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hpm
      rcases hpm with rfl | rfl | rfl | rfl | rfl
      · exact fun m => ⟨lane_sliceL_lt (fun k _ => (sp_C_2_B_bd 3 _).1) m, lane_sliceL_lt (fun k _ => (sp_C_2_B_bd 3 _).2) m⟩
      · exact fun m => ⟨lane_sliceL_lt (fun k _ => (sp_C_3_B_bd 3 _).1) m, lane_sliceL_lt (fun k _ => (sp_C_3_B_bd 3 _).2) m⟩
      · exact fun m => ⟨lane_sliceL_lt (fun k _ => (sp_C_4_B_bd 3 _).1) m, lane_sliceL_lt (fun k _ => (sp_C_4_B_bd 3 _).2) m⟩
      · exact fun m => ⟨lane_sliceL_lt (fun k _ => (sp_C_5_B_bd 3 _).1) m, lane_sliceL_lt (fun k _ => (sp_C_5_B_bd 3 _).2) m⟩
      · exact fun m => ⟨lane_sliceL_lt (fun k _ => (sp_C_6_B_bd 3 _).1) m, lane_sliceL_lt (fun k _ => (sp_C_6_B_bd 3 _).2) m⟩) t
    have heq : (laneInt 80 (zone_C_15_bs.getD 3 (0, 0)).1 (zone_C_15_bs.getD 3 (0, 0)).2 t : ℝ) = (([(sliceL 80 3840 256 sp_C_2_Bp_3, sliceL 80 3840 256 sp_C_2_Bm_3), (sliceL 80 3840 256 sp_C_3_Bp_3, sliceL 80 3840 256 sp_C_3_Bm_3), (sliceL 80 3840 256 sp_C_4_Bp_3, sliceL 80 3840 256 sp_C_4_Bm_3), (sliceL 80 3840 256 sp_C_5_Bp_3, sliceL 80 3840 256 sp_C_5_Bm_3), (sliceL 80 3840 256 sp_C_6_Bp_3, sliceL 80 3840 256 sp_C_6_Bm_3)].map fun pm => laneInt 80 pm.1 pm.2 t).sum : ℝ) := by change (laneInt 80 z_C_15_bp_3 z_C_15_bm_3 t : ℝ) = _; rw [z_C_15_bp_3_eq, z_C_15_bm_3_eq]; exact_mod_cast hsl
    rw [heq]; simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, Int.cast_add, laneInt_sliceL 80 3840 256 _ _ t _ht, show 3840 + t = j - 2048 by omega, sp_C_2_BpFn, sp_C_2_BmFn, sp_C_3_BpFn, sp_C_3_BmFn, sp_C_4_BpFn, sp_C_4_BmFn, sp_C_5_BpFn, sp_C_5_BmFn, sp_C_6_BpFn, sp_C_6_BmFn]; norm_num; ring
  | 4 =>
    have hsl := sum_list_laneInt (W := 80) (B := 74) (by omega) [(sliceL 80 3840 256 sp_C_2_Bp_4, sliceL 80 3840 256 sp_C_2_Bm_4), (sliceL 80 3840 256 sp_C_3_Bp_4, sliceL 80 3840 256 sp_C_3_Bm_4), (sliceL 80 3840 256 sp_C_4_Bp_4, sliceL 80 3840 256 sp_C_4_Bm_4), (sliceL 80 3840 256 sp_C_5_Bp_4, sliceL 80 3840 256 sp_C_5_Bm_4), (sliceL 80 3840 256 sp_C_6_Bp_4, sliceL 80 3840 256 sp_C_6_Bm_4)] (by norm_num) (fun pm hpm => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hpm
      rcases hpm with rfl | rfl | rfl | rfl | rfl
      · exact fun m => ⟨lane_sliceL_lt (fun k _ => (sp_C_2_B_bd 4 _).1) m, lane_sliceL_lt (fun k _ => (sp_C_2_B_bd 4 _).2) m⟩
      · exact fun m => ⟨lane_sliceL_lt (fun k _ => (sp_C_3_B_bd 4 _).1) m, lane_sliceL_lt (fun k _ => (sp_C_3_B_bd 4 _).2) m⟩
      · exact fun m => ⟨lane_sliceL_lt (fun k _ => (sp_C_4_B_bd 4 _).1) m, lane_sliceL_lt (fun k _ => (sp_C_4_B_bd 4 _).2) m⟩
      · exact fun m => ⟨lane_sliceL_lt (fun k _ => (sp_C_5_B_bd 4 _).1) m, lane_sliceL_lt (fun k _ => (sp_C_5_B_bd 4 _).2) m⟩
      · exact fun m => ⟨lane_sliceL_lt (fun k _ => (sp_C_6_B_bd 4 _).1) m, lane_sliceL_lt (fun k _ => (sp_C_6_B_bd 4 _).2) m⟩) t
    have heq : (laneInt 80 (zone_C_15_bs.getD 4 (0, 0)).1 (zone_C_15_bs.getD 4 (0, 0)).2 t : ℝ) = (([(sliceL 80 3840 256 sp_C_2_Bp_4, sliceL 80 3840 256 sp_C_2_Bm_4), (sliceL 80 3840 256 sp_C_3_Bp_4, sliceL 80 3840 256 sp_C_3_Bm_4), (sliceL 80 3840 256 sp_C_4_Bp_4, sliceL 80 3840 256 sp_C_4_Bm_4), (sliceL 80 3840 256 sp_C_5_Bp_4, sliceL 80 3840 256 sp_C_5_Bm_4), (sliceL 80 3840 256 sp_C_6_Bp_4, sliceL 80 3840 256 sp_C_6_Bm_4)].map fun pm => laneInt 80 pm.1 pm.2 t).sum : ℝ) := by change (laneInt 80 z_C_15_bp_4 z_C_15_bm_4 t : ℝ) = _; rw [z_C_15_bp_4_eq, z_C_15_bm_4_eq]; exact_mod_cast hsl
    rw [heq]; simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, Int.cast_add, laneInt_sliceL 80 3840 256 _ _ t _ht, show 3840 + t = j - 2048 by omega, sp_C_2_BpFn, sp_C_2_BmFn, sp_C_3_BpFn, sp_C_3_BmFn, sp_C_4_BpFn, sp_C_4_BmFn, sp_C_5_BpFn, sp_C_5_BmFn, sp_C_6_BpFn, sp_C_6_BmFn]; norm_num; ring
  | 5 =>
    have hsl := sum_list_laneInt (W := 80) (B := 74) (by omega) [(sliceL 80 3840 256 sp_C_2_Bp_5, sliceL 80 3840 256 sp_C_2_Bm_5), (sliceL 80 3840 256 sp_C_3_Bp_5, sliceL 80 3840 256 sp_C_3_Bm_5), (sliceL 80 3840 256 sp_C_4_Bp_5, sliceL 80 3840 256 sp_C_4_Bm_5), (sliceL 80 3840 256 sp_C_5_Bp_5, sliceL 80 3840 256 sp_C_5_Bm_5), (sliceL 80 3840 256 sp_C_6_Bp_5, sliceL 80 3840 256 sp_C_6_Bm_5)] (by norm_num) (fun pm hpm => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hpm
      rcases hpm with rfl | rfl | rfl | rfl | rfl
      · exact fun m => ⟨lane_sliceL_lt (fun k _ => (sp_C_2_B_bd 5 _).1) m, lane_sliceL_lt (fun k _ => (sp_C_2_B_bd 5 _).2) m⟩
      · exact fun m => ⟨lane_sliceL_lt (fun k _ => (sp_C_3_B_bd 5 _).1) m, lane_sliceL_lt (fun k _ => (sp_C_3_B_bd 5 _).2) m⟩
      · exact fun m => ⟨lane_sliceL_lt (fun k _ => (sp_C_4_B_bd 5 _).1) m, lane_sliceL_lt (fun k _ => (sp_C_4_B_bd 5 _).2) m⟩
      · exact fun m => ⟨lane_sliceL_lt (fun k _ => (sp_C_5_B_bd 5 _).1) m, lane_sliceL_lt (fun k _ => (sp_C_5_B_bd 5 _).2) m⟩
      · exact fun m => ⟨lane_sliceL_lt (fun k _ => (sp_C_6_B_bd 5 _).1) m, lane_sliceL_lt (fun k _ => (sp_C_6_B_bd 5 _).2) m⟩) t
    have heq : (laneInt 80 (zone_C_15_bs.getD 5 (0, 0)).1 (zone_C_15_bs.getD 5 (0, 0)).2 t : ℝ) = (([(sliceL 80 3840 256 sp_C_2_Bp_5, sliceL 80 3840 256 sp_C_2_Bm_5), (sliceL 80 3840 256 sp_C_3_Bp_5, sliceL 80 3840 256 sp_C_3_Bm_5), (sliceL 80 3840 256 sp_C_4_Bp_5, sliceL 80 3840 256 sp_C_4_Bm_5), (sliceL 80 3840 256 sp_C_5_Bp_5, sliceL 80 3840 256 sp_C_5_Bm_5), (sliceL 80 3840 256 sp_C_6_Bp_5, sliceL 80 3840 256 sp_C_6_Bm_5)].map fun pm => laneInt 80 pm.1 pm.2 t).sum : ℝ) := by change (laneInt 80 z_C_15_bp_5 z_C_15_bm_5 t : ℝ) = _; rw [z_C_15_bp_5_eq, z_C_15_bm_5_eq]; exact_mod_cast hsl
    rw [heq]; simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, Int.cast_add, laneInt_sliceL 80 3840 256 _ _ t _ht, show 3840 + t = j - 2048 by omega, sp_C_2_BpFn, sp_C_2_BmFn, sp_C_3_BpFn, sp_C_3_BmFn, sp_C_4_BpFn, sp_C_4_BmFn, sp_C_5_BpFn, sp_C_5_BmFn, sp_C_6_BpFn, sp_C_6_BmFn]; norm_num; ring
  | 6 =>
    have hsl := sum_list_laneInt (W := 80) (B := 74) (by omega) [(sliceL 80 3840 256 sp_C_2_Bp_6, sliceL 80 3840 256 sp_C_2_Bm_6), (sliceL 80 3840 256 sp_C_3_Bp_6, sliceL 80 3840 256 sp_C_3_Bm_6), (sliceL 80 3840 256 sp_C_4_Bp_6, sliceL 80 3840 256 sp_C_4_Bm_6), (sliceL 80 3840 256 sp_C_5_Bp_6, sliceL 80 3840 256 sp_C_5_Bm_6), (sliceL 80 3840 256 sp_C_6_Bp_6, sliceL 80 3840 256 sp_C_6_Bm_6)] (by norm_num) (fun pm hpm => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hpm
      rcases hpm with rfl | rfl | rfl | rfl | rfl
      · exact fun m => ⟨lane_sliceL_lt (fun k _ => (sp_C_2_B_bd 6 _).1) m, lane_sliceL_lt (fun k _ => (sp_C_2_B_bd 6 _).2) m⟩
      · exact fun m => ⟨lane_sliceL_lt (fun k _ => (sp_C_3_B_bd 6 _).1) m, lane_sliceL_lt (fun k _ => (sp_C_3_B_bd 6 _).2) m⟩
      · exact fun m => ⟨lane_sliceL_lt (fun k _ => (sp_C_4_B_bd 6 _).1) m, lane_sliceL_lt (fun k _ => (sp_C_4_B_bd 6 _).2) m⟩
      · exact fun m => ⟨lane_sliceL_lt (fun k _ => (sp_C_5_B_bd 6 _).1) m, lane_sliceL_lt (fun k _ => (sp_C_5_B_bd 6 _).2) m⟩
      · exact fun m => ⟨lane_sliceL_lt (fun k _ => (sp_C_6_B_bd 6 _).1) m, lane_sliceL_lt (fun k _ => (sp_C_6_B_bd 6 _).2) m⟩) t
    have heq : (laneInt 80 (zone_C_15_bs.getD 6 (0, 0)).1 (zone_C_15_bs.getD 6 (0, 0)).2 t : ℝ) = (([(sliceL 80 3840 256 sp_C_2_Bp_6, sliceL 80 3840 256 sp_C_2_Bm_6), (sliceL 80 3840 256 sp_C_3_Bp_6, sliceL 80 3840 256 sp_C_3_Bm_6), (sliceL 80 3840 256 sp_C_4_Bp_6, sliceL 80 3840 256 sp_C_4_Bm_6), (sliceL 80 3840 256 sp_C_5_Bp_6, sliceL 80 3840 256 sp_C_5_Bm_6), (sliceL 80 3840 256 sp_C_6_Bp_6, sliceL 80 3840 256 sp_C_6_Bm_6)].map fun pm => laneInt 80 pm.1 pm.2 t).sum : ℝ) := by change (laneInt 80 z_C_15_bp_6 z_C_15_bm_6 t : ℝ) = _; rw [z_C_15_bp_6_eq, z_C_15_bm_6_eq]; exact_mod_cast hsl
    rw [heq]; simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, Int.cast_add, laneInt_sliceL 80 3840 256 _ _ t _ht, show 3840 + t = j - 2048 by omega, sp_C_2_BpFn, sp_C_2_BmFn, sp_C_3_BpFn, sp_C_3_BmFn, sp_C_4_BpFn, sp_C_4_BmFn, sp_C_5_BpFn, sp_C_5_BmFn, sp_C_6_BpFn, sp_C_6_BmFn]; norm_num; ring
  | 7 =>
    have hsl := sum_list_laneInt (W := 80) (B := 74) (by omega) [(sliceL 80 3840 256 sp_C_2_Bp_7, sliceL 80 3840 256 sp_C_2_Bm_7), (sliceL 80 3840 256 sp_C_3_Bp_7, sliceL 80 3840 256 sp_C_3_Bm_7), (sliceL 80 3840 256 sp_C_4_Bp_7, sliceL 80 3840 256 sp_C_4_Bm_7), (sliceL 80 3840 256 sp_C_5_Bp_7, sliceL 80 3840 256 sp_C_5_Bm_7), (sliceL 80 3840 256 sp_C_6_Bp_7, sliceL 80 3840 256 sp_C_6_Bm_7)] (by norm_num) (fun pm hpm => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hpm
      rcases hpm with rfl | rfl | rfl | rfl | rfl
      · exact fun m => ⟨lane_sliceL_lt (fun k _ => (sp_C_2_B_bd 7 _).1) m, lane_sliceL_lt (fun k _ => (sp_C_2_B_bd 7 _).2) m⟩
      · exact fun m => ⟨lane_sliceL_lt (fun k _ => (sp_C_3_B_bd 7 _).1) m, lane_sliceL_lt (fun k _ => (sp_C_3_B_bd 7 _).2) m⟩
      · exact fun m => ⟨lane_sliceL_lt (fun k _ => (sp_C_4_B_bd 7 _).1) m, lane_sliceL_lt (fun k _ => (sp_C_4_B_bd 7 _).2) m⟩
      · exact fun m => ⟨lane_sliceL_lt (fun k _ => (sp_C_5_B_bd 7 _).1) m, lane_sliceL_lt (fun k _ => (sp_C_5_B_bd 7 _).2) m⟩
      · exact fun m => ⟨lane_sliceL_lt (fun k _ => (sp_C_6_B_bd 7 _).1) m, lane_sliceL_lt (fun k _ => (sp_C_6_B_bd 7 _).2) m⟩) t
    have heq : (laneInt 80 (zone_C_15_bs.getD 7 (0, 0)).1 (zone_C_15_bs.getD 7 (0, 0)).2 t : ℝ) = (([(sliceL 80 3840 256 sp_C_2_Bp_7, sliceL 80 3840 256 sp_C_2_Bm_7), (sliceL 80 3840 256 sp_C_3_Bp_7, sliceL 80 3840 256 sp_C_3_Bm_7), (sliceL 80 3840 256 sp_C_4_Bp_7, sliceL 80 3840 256 sp_C_4_Bm_7), (sliceL 80 3840 256 sp_C_5_Bp_7, sliceL 80 3840 256 sp_C_5_Bm_7), (sliceL 80 3840 256 sp_C_6_Bp_7, sliceL 80 3840 256 sp_C_6_Bm_7)].map fun pm => laneInt 80 pm.1 pm.2 t).sum : ℝ) := by change (laneInt 80 z_C_15_bp_7 z_C_15_bm_7 t : ℝ) = _; rw [z_C_15_bp_7_eq, z_C_15_bm_7_eq]; exact_mod_cast hsl
    rw [heq]; simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, Int.cast_add, laneInt_sliceL 80 3840 256 _ _ t _ht, show 3840 + t = j - 2048 by omega, sp_C_2_BpFn, sp_C_2_BmFn, sp_C_3_BpFn, sp_C_3_BmFn, sp_C_4_BpFn, sp_C_4_BmFn, sp_C_5_BpFn, sp_C_5_BmFn, sp_C_6_BpFn, sp_C_6_BmFn]; norm_num; ring
  | 8 =>
    have hsl := sum_list_laneInt (W := 80) (B := 74) (by omega) [(sliceL 80 3840 256 sp_C_2_Bp_8, sliceL 80 3840 256 sp_C_2_Bm_8), (sliceL 80 3840 256 sp_C_3_Bp_8, sliceL 80 3840 256 sp_C_3_Bm_8), (sliceL 80 3840 256 sp_C_4_Bp_8, sliceL 80 3840 256 sp_C_4_Bm_8), (sliceL 80 3840 256 sp_C_5_Bp_8, sliceL 80 3840 256 sp_C_5_Bm_8), (sliceL 80 3840 256 sp_C_6_Bp_8, sliceL 80 3840 256 sp_C_6_Bm_8)] (by norm_num) (fun pm hpm => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hpm
      rcases hpm with rfl | rfl | rfl | rfl | rfl
      · exact fun m => ⟨lane_sliceL_lt (fun k _ => (sp_C_2_B_bd 8 _).1) m, lane_sliceL_lt (fun k _ => (sp_C_2_B_bd 8 _).2) m⟩
      · exact fun m => ⟨lane_sliceL_lt (fun k _ => (sp_C_3_B_bd 8 _).1) m, lane_sliceL_lt (fun k _ => (sp_C_3_B_bd 8 _).2) m⟩
      · exact fun m => ⟨lane_sliceL_lt (fun k _ => (sp_C_4_B_bd 8 _).1) m, lane_sliceL_lt (fun k _ => (sp_C_4_B_bd 8 _).2) m⟩
      · exact fun m => ⟨lane_sliceL_lt (fun k _ => (sp_C_5_B_bd 8 _).1) m, lane_sliceL_lt (fun k _ => (sp_C_5_B_bd 8 _).2) m⟩
      · exact fun m => ⟨lane_sliceL_lt (fun k _ => (sp_C_6_B_bd 8 _).1) m, lane_sliceL_lt (fun k _ => (sp_C_6_B_bd 8 _).2) m⟩) t
    have heq : (laneInt 80 (zone_C_15_bs.getD 8 (0, 0)).1 (zone_C_15_bs.getD 8 (0, 0)).2 t : ℝ) = (([(sliceL 80 3840 256 sp_C_2_Bp_8, sliceL 80 3840 256 sp_C_2_Bm_8), (sliceL 80 3840 256 sp_C_3_Bp_8, sliceL 80 3840 256 sp_C_3_Bm_8), (sliceL 80 3840 256 sp_C_4_Bp_8, sliceL 80 3840 256 sp_C_4_Bm_8), (sliceL 80 3840 256 sp_C_5_Bp_8, sliceL 80 3840 256 sp_C_5_Bm_8), (sliceL 80 3840 256 sp_C_6_Bp_8, sliceL 80 3840 256 sp_C_6_Bm_8)].map fun pm => laneInt 80 pm.1 pm.2 t).sum : ℝ) := by change (laneInt 80 z_C_15_bp_8 z_C_15_bm_8 t : ℝ) = _; rw [z_C_15_bp_8_eq, z_C_15_bm_8_eq]; exact_mod_cast hsl
    rw [heq]; simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, Int.cast_add, laneInt_sliceL 80 3840 256 _ _ t _ht, show 3840 + t = j - 2048 by omega, sp_C_2_BpFn, sp_C_2_BmFn, sp_C_3_BpFn, sp_C_3_BmFn, sp_C_4_BpFn, sp_C_4_BmFn, sp_C_5_BpFn, sp_C_5_BmFn, sp_C_6_BpFn, sp_C_6_BmFn]; norm_num; ring
  | 9 =>
    have hsl := sum_list_laneInt (W := 80) (B := 74) (by omega) [(sliceL 80 3840 256 sp_C_2_Bp_9, sliceL 80 3840 256 sp_C_2_Bm_9), (sliceL 80 3840 256 sp_C_3_Bp_9, sliceL 80 3840 256 sp_C_3_Bm_9), (sliceL 80 3840 256 sp_C_4_Bp_9, sliceL 80 3840 256 sp_C_4_Bm_9), (sliceL 80 3840 256 sp_C_5_Bp_9, sliceL 80 3840 256 sp_C_5_Bm_9), (sliceL 80 3840 256 sp_C_6_Bp_9, sliceL 80 3840 256 sp_C_6_Bm_9)] (by norm_num) (fun pm hpm => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hpm
      rcases hpm with rfl | rfl | rfl | rfl | rfl
      · exact fun m => ⟨lane_sliceL_lt (fun k _ => (sp_C_2_B_bd 9 _).1) m, lane_sliceL_lt (fun k _ => (sp_C_2_B_bd 9 _).2) m⟩
      · exact fun m => ⟨lane_sliceL_lt (fun k _ => (sp_C_3_B_bd 9 _).1) m, lane_sliceL_lt (fun k _ => (sp_C_3_B_bd 9 _).2) m⟩
      · exact fun m => ⟨lane_sliceL_lt (fun k _ => (sp_C_4_B_bd 9 _).1) m, lane_sliceL_lt (fun k _ => (sp_C_4_B_bd 9 _).2) m⟩
      · exact fun m => ⟨lane_sliceL_lt (fun k _ => (sp_C_5_B_bd 9 _).1) m, lane_sliceL_lt (fun k _ => (sp_C_5_B_bd 9 _).2) m⟩
      · exact fun m => ⟨lane_sliceL_lt (fun k _ => (sp_C_6_B_bd 9 _).1) m, lane_sliceL_lt (fun k _ => (sp_C_6_B_bd 9 _).2) m⟩) t
    have heq : (laneInt 80 (zone_C_15_bs.getD 9 (0, 0)).1 (zone_C_15_bs.getD 9 (0, 0)).2 t : ℝ) = (([(sliceL 80 3840 256 sp_C_2_Bp_9, sliceL 80 3840 256 sp_C_2_Bm_9), (sliceL 80 3840 256 sp_C_3_Bp_9, sliceL 80 3840 256 sp_C_3_Bm_9), (sliceL 80 3840 256 sp_C_4_Bp_9, sliceL 80 3840 256 sp_C_4_Bm_9), (sliceL 80 3840 256 sp_C_5_Bp_9, sliceL 80 3840 256 sp_C_5_Bm_9), (sliceL 80 3840 256 sp_C_6_Bp_9, sliceL 80 3840 256 sp_C_6_Bm_9)].map fun pm => laneInt 80 pm.1 pm.2 t).sum : ℝ) := by change (laneInt 80 z_C_15_bp_9 z_C_15_bm_9 t : ℝ) = _; rw [z_C_15_bp_9_eq, z_C_15_bm_9_eq]; exact_mod_cast hsl
    rw [heq]; simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, Int.cast_add, laneInt_sliceL 80 3840 256 _ _ t _ht, show 3840 + t = j - 2048 by omega, sp_C_2_BpFn, sp_C_2_BmFn, sp_C_3_BpFn, sp_C_3_BmFn, sp_C_4_BpFn, sp_C_4_BmFn, sp_C_5_BpFn, sp_C_5_BmFn, sp_C_6_BpFn, sp_C_6_BmFn]; norm_num; ring
  | 10 =>
    have hsl := sum_list_laneInt (W := 80) (B := 74) (by omega) [(sliceL 80 3840 256 sp_C_3_Bp_10, sliceL 80 3840 256 sp_C_3_Bm_10), (sliceL 80 3840 256 sp_C_4_Bp_10, sliceL 80 3840 256 sp_C_4_Bm_10), (sliceL 80 3840 256 sp_C_5_Bp_10, sliceL 80 3840 256 sp_C_5_Bm_10), (sliceL 80 3840 256 sp_C_6_Bp_10, sliceL 80 3840 256 sp_C_6_Bm_10)] (by norm_num) (fun pm hpm => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hpm
      rcases hpm with rfl | rfl | rfl | rfl
      · exact fun m => ⟨lane_sliceL_lt (fun k _ => (sp_C_3_B_bd 10 _).1) m, lane_sliceL_lt (fun k _ => (sp_C_3_B_bd 10 _).2) m⟩
      · exact fun m => ⟨lane_sliceL_lt (fun k _ => (sp_C_4_B_bd 10 _).1) m, lane_sliceL_lt (fun k _ => (sp_C_4_B_bd 10 _).2) m⟩
      · exact fun m => ⟨lane_sliceL_lt (fun k _ => (sp_C_5_B_bd 10 _).1) m, lane_sliceL_lt (fun k _ => (sp_C_5_B_bd 10 _).2) m⟩
      · exact fun m => ⟨lane_sliceL_lt (fun k _ => (sp_C_6_B_bd 10 _).1) m, lane_sliceL_lt (fun k _ => (sp_C_6_B_bd 10 _).2) m⟩) t
    have heq : (laneInt 80 (zone_C_15_bs.getD 10 (0, 0)).1 (zone_C_15_bs.getD 10 (0, 0)).2 t : ℝ) = (([(sliceL 80 3840 256 sp_C_3_Bp_10, sliceL 80 3840 256 sp_C_3_Bm_10), (sliceL 80 3840 256 sp_C_4_Bp_10, sliceL 80 3840 256 sp_C_4_Bm_10), (sliceL 80 3840 256 sp_C_5_Bp_10, sliceL 80 3840 256 sp_C_5_Bm_10), (sliceL 80 3840 256 sp_C_6_Bp_10, sliceL 80 3840 256 sp_C_6_Bm_10)].map fun pm => laneInt 80 pm.1 pm.2 t).sum : ℝ) := by change (laneInt 80 z_C_15_bp_10 z_C_15_bm_10 t : ℝ) = _; rw [z_C_15_bp_10_eq, z_C_15_bm_10_eq]; exact_mod_cast hsl
    rw [heq]; simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, Int.cast_add, laneInt_sliceL 80 3840 256 _ _ t _ht, show 3840 + t = j - 2048 by omega, sp_C_3_BpFn, sp_C_3_BmFn, sp_C_4_BpFn, sp_C_4_BmFn, sp_C_5_BpFn, sp_C_5_BmFn, sp_C_6_BpFn, sp_C_6_BmFn]; norm_num; ring
  | 11 =>
    have hsl := sum_list_laneInt (W := 80) (B := 74) (by omega) [(sliceL 80 3840 256 sp_C_3_Bp_11, sliceL 80 3840 256 sp_C_3_Bm_11), (sliceL 80 3840 256 sp_C_4_Bp_11, sliceL 80 3840 256 sp_C_4_Bm_11), (sliceL 80 3840 256 sp_C_5_Bp_11, sliceL 80 3840 256 sp_C_5_Bm_11), (sliceL 80 3840 256 sp_C_6_Bp_11, sliceL 80 3840 256 sp_C_6_Bm_11)] (by norm_num) (fun pm hpm => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hpm
      rcases hpm with rfl | rfl | rfl | rfl
      · exact fun m => ⟨lane_sliceL_lt (fun k _ => (sp_C_3_B_bd 11 _).1) m, lane_sliceL_lt (fun k _ => (sp_C_3_B_bd 11 _).2) m⟩
      · exact fun m => ⟨lane_sliceL_lt (fun k _ => (sp_C_4_B_bd 11 _).1) m, lane_sliceL_lt (fun k _ => (sp_C_4_B_bd 11 _).2) m⟩
      · exact fun m => ⟨lane_sliceL_lt (fun k _ => (sp_C_5_B_bd 11 _).1) m, lane_sliceL_lt (fun k _ => (sp_C_5_B_bd 11 _).2) m⟩
      · exact fun m => ⟨lane_sliceL_lt (fun k _ => (sp_C_6_B_bd 11 _).1) m, lane_sliceL_lt (fun k _ => (sp_C_6_B_bd 11 _).2) m⟩) t
    have heq : (laneInt 80 (zone_C_15_bs.getD 11 (0, 0)).1 (zone_C_15_bs.getD 11 (0, 0)).2 t : ℝ) = (([(sliceL 80 3840 256 sp_C_3_Bp_11, sliceL 80 3840 256 sp_C_3_Bm_11), (sliceL 80 3840 256 sp_C_4_Bp_11, sliceL 80 3840 256 sp_C_4_Bm_11), (sliceL 80 3840 256 sp_C_5_Bp_11, sliceL 80 3840 256 sp_C_5_Bm_11), (sliceL 80 3840 256 sp_C_6_Bp_11, sliceL 80 3840 256 sp_C_6_Bm_11)].map fun pm => laneInt 80 pm.1 pm.2 t).sum : ℝ) := by change (laneInt 80 z_C_15_bp_11 z_C_15_bm_11 t : ℝ) = _; rw [z_C_15_bp_11_eq, z_C_15_bm_11_eq]; exact_mod_cast hsl
    rw [heq]; simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, Int.cast_add, laneInt_sliceL 80 3840 256 _ _ t _ht, show 3840 + t = j - 2048 by omega, sp_C_3_BpFn, sp_C_3_BmFn, sp_C_4_BpFn, sp_C_4_BmFn, sp_C_5_BpFn, sp_C_5_BmFn, sp_C_6_BpFn, sp_C_6_BmFn]; norm_num; ring
  | 12 =>
    have hsl := sum_list_laneInt (W := 80) (B := 74) (by omega) [(sliceL 80 3840 256 sp_C_4_Bp_12, sliceL 80 3840 256 sp_C_4_Bm_12), (sliceL 80 3840 256 sp_C_5_Bp_12, sliceL 80 3840 256 sp_C_5_Bm_12), (sliceL 80 3840 256 sp_C_6_Bp_12, sliceL 80 3840 256 sp_C_6_Bm_12)] (by norm_num) (fun pm hpm => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hpm
      rcases hpm with rfl | rfl | rfl
      · exact fun m => ⟨lane_sliceL_lt (fun k _ => (sp_C_4_B_bd 12 _).1) m, lane_sliceL_lt (fun k _ => (sp_C_4_B_bd 12 _).2) m⟩
      · exact fun m => ⟨lane_sliceL_lt (fun k _ => (sp_C_5_B_bd 12 _).1) m, lane_sliceL_lt (fun k _ => (sp_C_5_B_bd 12 _).2) m⟩
      · exact fun m => ⟨lane_sliceL_lt (fun k _ => (sp_C_6_B_bd 12 _).1) m, lane_sliceL_lt (fun k _ => (sp_C_6_B_bd 12 _).2) m⟩) t
    have heq : (laneInt 80 (zone_C_15_bs.getD 12 (0, 0)).1 (zone_C_15_bs.getD 12 (0, 0)).2 t : ℝ) = (([(sliceL 80 3840 256 sp_C_4_Bp_12, sliceL 80 3840 256 sp_C_4_Bm_12), (sliceL 80 3840 256 sp_C_5_Bp_12, sliceL 80 3840 256 sp_C_5_Bm_12), (sliceL 80 3840 256 sp_C_6_Bp_12, sliceL 80 3840 256 sp_C_6_Bm_12)].map fun pm => laneInt 80 pm.1 pm.2 t).sum : ℝ) := by change (laneInt 80 z_C_15_bp_12 z_C_15_bm_12 t : ℝ) = _; rw [z_C_15_bp_12_eq, z_C_15_bm_12_eq]; exact_mod_cast hsl
    rw [heq]; simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, Int.cast_add, laneInt_sliceL 80 3840 256 _ _ t _ht, show 3840 + t = j - 2048 by omega, sp_C_4_BpFn, sp_C_4_BmFn, sp_C_5_BpFn, sp_C_5_BmFn, sp_C_6_BpFn, sp_C_6_BmFn]; norm_num; ring
  | 13 =>
    have hsl := sum_list_laneInt (W := 80) (B := 74) (by omega) [(sliceL 80 3840 256 sp_C_5_Bp_13, sliceL 80 3840 256 sp_C_5_Bm_13), (sliceL 80 3840 256 sp_C_6_Bp_13, sliceL 80 3840 256 sp_C_6_Bm_13)] (by norm_num) (fun pm hpm => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hpm
      rcases hpm with rfl | rfl
      · exact fun m => ⟨lane_sliceL_lt (fun k _ => (sp_C_5_B_bd 13 _).1) m, lane_sliceL_lt (fun k _ => (sp_C_5_B_bd 13 _).2) m⟩
      · exact fun m => ⟨lane_sliceL_lt (fun k _ => (sp_C_6_B_bd 13 _).1) m, lane_sliceL_lt (fun k _ => (sp_C_6_B_bd 13 _).2) m⟩) t
    have heq : (laneInt 80 (zone_C_15_bs.getD 13 (0, 0)).1 (zone_C_15_bs.getD 13 (0, 0)).2 t : ℝ) = (([(sliceL 80 3840 256 sp_C_5_Bp_13, sliceL 80 3840 256 sp_C_5_Bm_13), (sliceL 80 3840 256 sp_C_6_Bp_13, sliceL 80 3840 256 sp_C_6_Bm_13)].map fun pm => laneInt 80 pm.1 pm.2 t).sum : ℝ) := by change (laneInt 80 z_C_15_bp_13 z_C_15_bm_13 t : ℝ) = _; rw [z_C_15_bp_13_eq, z_C_15_bm_13_eq]; exact_mod_cast hsl
    rw [heq]; simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, Int.cast_add, laneInt_sliceL 80 3840 256 _ _ t _ht, show 3840 + t = j - 2048 by omega, sp_C_5_BpFn, sp_C_5_BmFn, sp_C_6_BpFn, sp_C_6_BmFn]; norm_num
  | 14 =>
    have hsl := sum_list_laneInt (W := 80) (B := 74) (by omega) [(sliceL 80 3840 256 sp_C_5_Bp_14, sliceL 80 3840 256 sp_C_5_Bm_14), (sliceL 80 3840 256 sp_C_6_Bp_14, sliceL 80 3840 256 sp_C_6_Bm_14)] (by norm_num) (fun pm hpm => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hpm
      rcases hpm with rfl | rfl
      · exact fun m => ⟨lane_sliceL_lt (fun k _ => (sp_C_5_B_bd 14 _).1) m, lane_sliceL_lt (fun k _ => (sp_C_5_B_bd 14 _).2) m⟩
      · exact fun m => ⟨lane_sliceL_lt (fun k _ => (sp_C_6_B_bd 14 _).1) m, lane_sliceL_lt (fun k _ => (sp_C_6_B_bd 14 _).2) m⟩) t
    have heq : (laneInt 80 (zone_C_15_bs.getD 14 (0, 0)).1 (zone_C_15_bs.getD 14 (0, 0)).2 t : ℝ) = (([(sliceL 80 3840 256 sp_C_5_Bp_14, sliceL 80 3840 256 sp_C_5_Bm_14), (sliceL 80 3840 256 sp_C_6_Bp_14, sliceL 80 3840 256 sp_C_6_Bm_14)].map fun pm => laneInt 80 pm.1 pm.2 t).sum : ℝ) := by change (laneInt 80 z_C_15_bp_14 z_C_15_bm_14 t : ℝ) = _; rw [z_C_15_bp_14_eq, z_C_15_bm_14_eq]; exact_mod_cast hsl
    rw [heq]; simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, Int.cast_add, laneInt_sliceL 80 3840 256 _ _ t _ht, show 3840 + t = j - 2048 by omega, sp_C_5_BpFn, sp_C_5_BmFn, sp_C_6_BpFn, sp_C_6_BmFn]; norm_num
  | _ + 15 => omega

lemma shard_C_15 : ∀ y : ℝ, (2 * (5888 : ℝ) - 1) / (2 * 32) ≤ y → y ≤ (2 * (6144 : ℝ) - 1) / (2 * 32) → 0 < gsum allTriples y := by
  refine grid_cover_pos (Q := 32) (j0 := 5888) (j1 := 6144) (by omega) (by omega) fun j hj1 hj2 u hu => ?_
  set t := j - 5888 with ht_def
  have ht : t < 256 := by omega
  push_cast
  set y := (j : ℝ) / 32 + u / (2 * 32) with hy_def
  have hy_ge : (2 * (5888 : ℝ) - 1) / (2 * 32) ≤ y := by (have hjR : (5888 : ℝ) ≤ j := by exact_mod_cast hj1); rw [abs_le] at hu; dsimp [y]; linarith only [hjR, hu.1]
  have hck := checkZoneShard_sound 80 3044684630023864376012322848952 8 256 zone_C_15_bs _ zone_C_15_fs zone_C_15_ok t ht hu
  have hsum_sp := shard_C_15_sp hj1 ht ht_def
  have hlen_bs : zone_C_15_bs.length = 14 + 1 := rfl
  push_cast at hck
  simp only [hlen_bs, List.map_map, Function.comp_def, Int.cast_sum, Int.cast_mul, apply_ite Int.cast, Int.cast_zero, show (18446744073709551616 : ℝ) = 2 ^ 64 by norm_num] at hck
  rw [zone_poly_split 14 (fun i => (laneInt 80 (zone_C_15_bs.getD i (0, 0)).1 (zone_C_15_bs.getD i (0, 0)).2 t : ℝ)) _ zone_C_15_fs t u] at hck
  have hsp_rew : ∑ i ∈ range (14 + 1), (laneInt 80 (zone_C_15_bs.getD i (0, 0)).1 (zone_C_15_bs.getD i (0, 0)).2 t : ℝ) / 2 ^ 64 * u ^ i = (∑ p ∈ range (9 + 1), (laneInt 80 (sp_C_2_BpFn p) (sp_C_2_BmFn p) (j - 2048) : ℝ) / 2 ^ 64 * u ^ p) + (∑ p ∈ range (11 + 1), (laneInt 80 (sp_C_3_BpFn p) (sp_C_3_BmFn p) (j - 2048) : ℝ) / 2 ^ 64 * u ^ p) + (∑ p ∈ range (12 + 1), (laneInt 80 (sp_C_4_BpFn p) (sp_C_4_BmFn p) (j - 2048) : ℝ) / 2 ^ 64 * u ^ p) + (∑ p ∈ range (14 + 1), (laneInt 80 (sp_C_5_BpFn p) (sp_C_5_BmFn p) (j - 2048) : ℝ) / 2 ^ 64 * u ^ p) + (∑ p ∈ range (14 + 1), (laneInt 80 (sp_C_6_BpFn p) (sp_C_6_BmFn p) (j - 2048) : ℝ) / 2 ^ 64 * u ^ p) := by
    have h1 : ∀ i ∈ range (14 + 1), (laneInt 80 (zone_C_15_bs.getD i (0, 0)).1 (zone_C_15_bs.getD i (0, 0)).2 t : ℝ) / 2 ^ 64 * u ^ i = (if i < 10 then (laneInt 80 (sp_C_2_BpFn i) (sp_C_2_BmFn i) (j - 2048) : ℝ) / 2 ^ 64 * u ^ i else 0) + (if i < 12 then (laneInt 80 (sp_C_3_BpFn i) (sp_C_3_BmFn i) (j - 2048) : ℝ) / 2 ^ 64 * u ^ i else 0) + (if i < 13 then (laneInt 80 (sp_C_4_BpFn i) (sp_C_4_BmFn i) (j - 2048) : ℝ) / 2 ^ 64 * u ^ i else 0) + (if i < 15 then (laneInt 80 (sp_C_5_BpFn i) (sp_C_5_BmFn i) (j - 2048) : ℝ) / 2 ^ 64 * u ^ i else 0) + (if i < 15 then (laneInt 80 (sp_C_6_BpFn i) (sp_C_6_BmFn i) (j - 2048) : ℝ) / 2 ^ 64 * u ^ i else 0) := fun i hi => by rw [hsum_sp i (Finset.mem_range.mp hi)]; simp only [add_div, add_mul, ite_div, zero_div, ite_mul, zero_mul]
    rw [Finset.sum_congr rfl h1]; simp only [Finset.sum_add_distrib]
    rw [sum_range_ite_lt_C (14 + 1) (9 + 1) _ (by omega), sum_range_ite_lt_C (14 + 1) (11 + 1) _ (by omega), sum_range_ite_lt_C (14 + 1) (12 + 1) _ (by omega), sum_range_ite_lt_C (14 + 1) (14 + 1) _ (by omega), sum_range_ite_lt_C (14 + 1) (14 + 1) _ (by omega)]
  have hg_eq := allTriples_eq_C y
  have hcTf := cT_ft_abs_le (y := y) (by linarith only [hy_ge])
  rw [z_C_15_tf_eq] at hck
  have htf_l : (lane 80 (sliceL 80 768 256 tf_zoneC) t : ℝ) / 2 ^ 64 - ((5327 : ℝ) / 50000000000000000000) ≤ ((1082747501 : ℝ) / 140737488355328) * gb (1 / 1024) 220 y := by
    rw [lane_sliceL 80 768 256 tf_zoneC t ht, show 768 + t = j - 5120 by omega, tf_zoneC_lane j (by omega) (by omega)]
    rw [show y = (j : ℝ) / 32 + 1 / (2 * 32) * u by dsimp [y]; ring]
    exact tail_floor_lower (Q := 32) (j := j) (jT := 7040) (by norm_num) (by norm_num) (by omega) (by positivity) (by norm_num) hu (by norm_num) (tf_half_sound _ (by omega))
  have hsp0 := sp_om_C_0 (y := y) (by linarith only [hy_ge])
  have hft0 := ft_om_C_0 (y := y) (by linarith only [hy_ge])
  have hsp1 := sp_post_C_1 (y := y) (by linarith only [hy_ge])
  have hft1 := ft_om_C_1 (y := y) (by linarith only [hy_ge])
  have hsp2 := sp_C_2_sound (j := j) (by omega) (by omega) hu; rw [← hy_def] at hsp2
  have hft2 := ft_om_C_2 (y := y) (by linarith only [hy_ge])
  have hsp3 := sp_C_3_sound (j := j) (by omega) (by omega) hu; rw [← hy_def] at hsp3
  have hft3 := ft_om_C_3 (y := y) (by linarith only [hy_ge])
  have hsp4 := sp_C_4_sound (j := j) (by omega) (by omega) hu; rw [← hy_def] at hsp4
  have hft4 := ft_om_C_4 (y := y) (by linarith only [hy_ge])
  have hsp5 := sp_C_5_sound (j := j) (by omega) (by omega) hu; rw [← hy_def] at hsp5
  have hft5 := ft_om_C_5 (y := y) (by linarith only [hy_ge])
  have hsp6 := sp_C_6_sound (j := j) (by omega) (by omega) hu; rw [← hy_def] at hsp6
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
  simp only [zone_C_15_fs, List.map_nil, List.sum_nil, add_zero] at hck
  rw [hsp_rew] at hck
  linarith only [hck, hg_eq, htf_l, (abs_le.mp hcTf).1, (abs_le.mp hsp0).1, (abs_le.mp hft0).1, (abs_le.mp hsp1).1, (abs_le.mp hft1).1, (abs_le.mp hsp2).1, (abs_le.mp hft2).1, (abs_le.mp hsp3).1, (abs_le.mp hft3).1, (abs_le.mp hsp4).1, (abs_le.mp hft4).1, (abs_le.mp hsp5).1, (abs_le.mp hft5).1, (abs_le.mp hsp6).1, (abs_le.mp hft6).1, (abs_le.mp hsp7).1, (abs_le.mp hft7).1, (abs_le.mp hsp8).1, (abs_le.mp hft8).1, (abs_le.mp hsp9).1, (abs_le.mp hft9).1, (abs_le.mp hsp10).1, (abs_le.mp hft10).1, (abs_le.mp hsp11).1, (abs_le.mp hft11).1]

end SignUnc.Swar
