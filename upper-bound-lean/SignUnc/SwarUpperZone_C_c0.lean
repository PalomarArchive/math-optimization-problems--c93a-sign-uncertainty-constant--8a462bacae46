module

public import SignUnc.SwarUpperBase
import SignUnc.SwarUpperZone_C_om
import SignUnc.SwarUpperSp_C_1
import SignUnc.SwarUpperSp_C_2
import SignUnc.SwarUpperSp_C_3
import SignUnc.SwarUpperSp_C_4
import SignUnc.SwarUpperSp_C_5
import SignUnc.SwarUpperSp_C_6
import SUCert.SwarZone_C_0
import SUCert.SwarZone_C_1
import SUCert.SwarZone_C_2
import SUCert.SwarZone_C_3
import SignUnc.SwarUpperZone_B_c2

@[expose] public section

namespace SignUnc.Swar

open Finset BigOperators Real SignUnc SignUnc.Chk Ival.Ball

private lemma shard_C_0_sp {j t : ℕ} (_hj1 : 2048 ≤ j) (_ht : t < 256) (_ht_eq : t = j - 2048) :
    ∀ i < 15, (laneInt 80 (zone_C_0_bs.getD i (0, 0)).1 (zone_C_0_bs.getD i (0, 0)).2 t : ℝ) = (if i < 9 then (laneInt 80 (sp_C_1_BpFn i) (sp_C_1_BmFn i) (j - 2048) : ℝ) else 0) + (if i < 10 then (laneInt 80 (sp_C_2_BpFn i) (sp_C_2_BmFn i) (j - 2048) : ℝ) else 0) + (if i < 12 then (laneInt 80 (sp_C_3_BpFn i) (sp_C_3_BmFn i) (j - 2048) : ℝ) else 0) + (if i < 13 then (laneInt 80 (sp_C_4_BpFn i) (sp_C_4_BmFn i) (j - 2048) : ℝ) else 0) + (if i < 15 then (laneInt 80 (sp_C_5_BpFn i) (sp_C_5_BmFn i) (j - 2048) : ℝ) else 0) + (if i < 15 then (laneInt 80 (sp_C_6_BpFn i) (sp_C_6_BmFn i) (j - 2048) : ℝ) else 0) := by
  intro i hi; match i with
  | 0 =>
    have hsl := sum_list_laneInt (W := 80) (B := 74) (by omega) [(sliceL 80 0 256 sp_C_1_Bp_0, sliceL 80 0 256 sp_C_1_Bm_0), (sliceL 80 0 256 sp_C_2_Bp_0, sliceL 80 0 256 sp_C_2_Bm_0), (sliceL 80 0 256 sp_C_3_Bp_0, sliceL 80 0 256 sp_C_3_Bm_0), (sliceL 80 0 256 sp_C_4_Bp_0, sliceL 80 0 256 sp_C_4_Bm_0), (sliceL 80 0 256 sp_C_5_Bp_0, sliceL 80 0 256 sp_C_5_Bm_0), (sliceL 80 0 256 sp_C_6_Bp_0, sliceL 80 0 256 sp_C_6_Bm_0)] (by norm_num) (fun pm hpm => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hpm
      rcases hpm with rfl | rfl | rfl | rfl | rfl | rfl
      · exact fun m => ⟨lane_sliceL_lt (fun k _ => (sp_C_1_B_bd 0 _).1) m, lane_sliceL_lt (fun k _ => (sp_C_1_B_bd 0 _).2) m⟩
      · exact fun m => ⟨lane_sliceL_lt (fun k _ => (sp_C_2_B_bd 0 _).1) m, lane_sliceL_lt (fun k _ => (sp_C_2_B_bd 0 _).2) m⟩
      · exact fun m => ⟨lane_sliceL_lt (fun k _ => (sp_C_3_B_bd 0 _).1) m, lane_sliceL_lt (fun k _ => (sp_C_3_B_bd 0 _).2) m⟩
      · exact fun m => ⟨lane_sliceL_lt (fun k _ => (sp_C_4_B_bd 0 _).1) m, lane_sliceL_lt (fun k _ => (sp_C_4_B_bd 0 _).2) m⟩
      · exact fun m => ⟨lane_sliceL_lt (fun k _ => (sp_C_5_B_bd 0 _).1) m, lane_sliceL_lt (fun k _ => (sp_C_5_B_bd 0 _).2) m⟩
      · exact fun m => ⟨lane_sliceL_lt (fun k _ => (sp_C_6_B_bd 0 _).1) m, lane_sliceL_lt (fun k _ => (sp_C_6_B_bd 0 _).2) m⟩) t
    have heq : (laneInt 80 (zone_C_0_bs.getD 0 (0, 0)).1 (zone_C_0_bs.getD 0 (0, 0)).2 t : ℝ) = (([(sliceL 80 0 256 sp_C_1_Bp_0, sliceL 80 0 256 sp_C_1_Bm_0), (sliceL 80 0 256 sp_C_2_Bp_0, sliceL 80 0 256 sp_C_2_Bm_0), (sliceL 80 0 256 sp_C_3_Bp_0, sliceL 80 0 256 sp_C_3_Bm_0), (sliceL 80 0 256 sp_C_4_Bp_0, sliceL 80 0 256 sp_C_4_Bm_0), (sliceL 80 0 256 sp_C_5_Bp_0, sliceL 80 0 256 sp_C_5_Bm_0), (sliceL 80 0 256 sp_C_6_Bp_0, sliceL 80 0 256 sp_C_6_Bm_0)].map fun pm => laneInt 80 pm.1 pm.2 t).sum : ℝ) := by change (laneInt 80 z_C_0_bp_0 z_C_0_bm_0 t : ℝ) = _; rw [z_C_0_bp_0_eq, z_C_0_bm_0_eq]; exact_mod_cast hsl
    rw [heq]; simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, Int.cast_add, laneInt_sliceL 80 0 256 _ _ t _ht, show 0 + t = j - 2048 by omega, sp_C_1_BpFn, sp_C_1_BmFn, sp_C_2_BpFn, sp_C_2_BmFn, sp_C_3_BpFn, sp_C_3_BmFn, sp_C_4_BpFn, sp_C_4_BmFn, sp_C_5_BpFn, sp_C_5_BmFn, sp_C_6_BpFn, sp_C_6_BmFn]; norm_num; ring
  | 1 =>
    have hsl := sum_list_laneInt (W := 80) (B := 74) (by omega) [(sliceL 80 0 256 sp_C_1_Bp_1, sliceL 80 0 256 sp_C_1_Bm_1), (sliceL 80 0 256 sp_C_2_Bp_1, sliceL 80 0 256 sp_C_2_Bm_1), (sliceL 80 0 256 sp_C_3_Bp_1, sliceL 80 0 256 sp_C_3_Bm_1), (sliceL 80 0 256 sp_C_4_Bp_1, sliceL 80 0 256 sp_C_4_Bm_1), (sliceL 80 0 256 sp_C_5_Bp_1, sliceL 80 0 256 sp_C_5_Bm_1), (sliceL 80 0 256 sp_C_6_Bp_1, sliceL 80 0 256 sp_C_6_Bm_1)] (by norm_num) (fun pm hpm => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hpm
      rcases hpm with rfl | rfl | rfl | rfl | rfl | rfl
      · exact fun m => ⟨lane_sliceL_lt (fun k _ => (sp_C_1_B_bd 1 _).1) m, lane_sliceL_lt (fun k _ => (sp_C_1_B_bd 1 _).2) m⟩
      · exact fun m => ⟨lane_sliceL_lt (fun k _ => (sp_C_2_B_bd 1 _).1) m, lane_sliceL_lt (fun k _ => (sp_C_2_B_bd 1 _).2) m⟩
      · exact fun m => ⟨lane_sliceL_lt (fun k _ => (sp_C_3_B_bd 1 _).1) m, lane_sliceL_lt (fun k _ => (sp_C_3_B_bd 1 _).2) m⟩
      · exact fun m => ⟨lane_sliceL_lt (fun k _ => (sp_C_4_B_bd 1 _).1) m, lane_sliceL_lt (fun k _ => (sp_C_4_B_bd 1 _).2) m⟩
      · exact fun m => ⟨lane_sliceL_lt (fun k _ => (sp_C_5_B_bd 1 _).1) m, lane_sliceL_lt (fun k _ => (sp_C_5_B_bd 1 _).2) m⟩
      · exact fun m => ⟨lane_sliceL_lt (fun k _ => (sp_C_6_B_bd 1 _).1) m, lane_sliceL_lt (fun k _ => (sp_C_6_B_bd 1 _).2) m⟩) t
    have heq : (laneInt 80 (zone_C_0_bs.getD 1 (0, 0)).1 (zone_C_0_bs.getD 1 (0, 0)).2 t : ℝ) = (([(sliceL 80 0 256 sp_C_1_Bp_1, sliceL 80 0 256 sp_C_1_Bm_1), (sliceL 80 0 256 sp_C_2_Bp_1, sliceL 80 0 256 sp_C_2_Bm_1), (sliceL 80 0 256 sp_C_3_Bp_1, sliceL 80 0 256 sp_C_3_Bm_1), (sliceL 80 0 256 sp_C_4_Bp_1, sliceL 80 0 256 sp_C_4_Bm_1), (sliceL 80 0 256 sp_C_5_Bp_1, sliceL 80 0 256 sp_C_5_Bm_1), (sliceL 80 0 256 sp_C_6_Bp_1, sliceL 80 0 256 sp_C_6_Bm_1)].map fun pm => laneInt 80 pm.1 pm.2 t).sum : ℝ) := by change (laneInt 80 z_C_0_bp_1 z_C_0_bm_1 t : ℝ) = _; rw [z_C_0_bp_1_eq, z_C_0_bm_1_eq]; exact_mod_cast hsl
    rw [heq]; simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, Int.cast_add, laneInt_sliceL 80 0 256 _ _ t _ht, show 0 + t = j - 2048 by omega, sp_C_1_BpFn, sp_C_1_BmFn, sp_C_2_BpFn, sp_C_2_BmFn, sp_C_3_BpFn, sp_C_3_BmFn, sp_C_4_BpFn, sp_C_4_BmFn, sp_C_5_BpFn, sp_C_5_BmFn, sp_C_6_BpFn, sp_C_6_BmFn]; norm_num; ring
  | 2 =>
    have hsl := sum_list_laneInt (W := 80) (B := 74) (by omega) [(sliceL 80 0 256 sp_C_1_Bp_2, sliceL 80 0 256 sp_C_1_Bm_2), (sliceL 80 0 256 sp_C_2_Bp_2, sliceL 80 0 256 sp_C_2_Bm_2), (sliceL 80 0 256 sp_C_3_Bp_2, sliceL 80 0 256 sp_C_3_Bm_2), (sliceL 80 0 256 sp_C_4_Bp_2, sliceL 80 0 256 sp_C_4_Bm_2), (sliceL 80 0 256 sp_C_5_Bp_2, sliceL 80 0 256 sp_C_5_Bm_2), (sliceL 80 0 256 sp_C_6_Bp_2, sliceL 80 0 256 sp_C_6_Bm_2)] (by norm_num) (fun pm hpm => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hpm
      rcases hpm with rfl | rfl | rfl | rfl | rfl | rfl
      · exact fun m => ⟨lane_sliceL_lt (fun k _ => (sp_C_1_B_bd 2 _).1) m, lane_sliceL_lt (fun k _ => (sp_C_1_B_bd 2 _).2) m⟩
      · exact fun m => ⟨lane_sliceL_lt (fun k _ => (sp_C_2_B_bd 2 _).1) m, lane_sliceL_lt (fun k _ => (sp_C_2_B_bd 2 _).2) m⟩
      · exact fun m => ⟨lane_sliceL_lt (fun k _ => (sp_C_3_B_bd 2 _).1) m, lane_sliceL_lt (fun k _ => (sp_C_3_B_bd 2 _).2) m⟩
      · exact fun m => ⟨lane_sliceL_lt (fun k _ => (sp_C_4_B_bd 2 _).1) m, lane_sliceL_lt (fun k _ => (sp_C_4_B_bd 2 _).2) m⟩
      · exact fun m => ⟨lane_sliceL_lt (fun k _ => (sp_C_5_B_bd 2 _).1) m, lane_sliceL_lt (fun k _ => (sp_C_5_B_bd 2 _).2) m⟩
      · exact fun m => ⟨lane_sliceL_lt (fun k _ => (sp_C_6_B_bd 2 _).1) m, lane_sliceL_lt (fun k _ => (sp_C_6_B_bd 2 _).2) m⟩) t
    have heq : (laneInt 80 (zone_C_0_bs.getD 2 (0, 0)).1 (zone_C_0_bs.getD 2 (0, 0)).2 t : ℝ) = (([(sliceL 80 0 256 sp_C_1_Bp_2, sliceL 80 0 256 sp_C_1_Bm_2), (sliceL 80 0 256 sp_C_2_Bp_2, sliceL 80 0 256 sp_C_2_Bm_2), (sliceL 80 0 256 sp_C_3_Bp_2, sliceL 80 0 256 sp_C_3_Bm_2), (sliceL 80 0 256 sp_C_4_Bp_2, sliceL 80 0 256 sp_C_4_Bm_2), (sliceL 80 0 256 sp_C_5_Bp_2, sliceL 80 0 256 sp_C_5_Bm_2), (sliceL 80 0 256 sp_C_6_Bp_2, sliceL 80 0 256 sp_C_6_Bm_2)].map fun pm => laneInt 80 pm.1 pm.2 t).sum : ℝ) := by change (laneInt 80 z_C_0_bp_2 z_C_0_bm_2 t : ℝ) = _; rw [z_C_0_bp_2_eq, z_C_0_bm_2_eq]; exact_mod_cast hsl
    rw [heq]; simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, Int.cast_add, laneInt_sliceL 80 0 256 _ _ t _ht, show 0 + t = j - 2048 by omega, sp_C_1_BpFn, sp_C_1_BmFn, sp_C_2_BpFn, sp_C_2_BmFn, sp_C_3_BpFn, sp_C_3_BmFn, sp_C_4_BpFn, sp_C_4_BmFn, sp_C_5_BpFn, sp_C_5_BmFn, sp_C_6_BpFn, sp_C_6_BmFn]; norm_num; ring
  | 3 =>
    have hsl := sum_list_laneInt (W := 80) (B := 74) (by omega) [(sliceL 80 0 256 sp_C_1_Bp_3, sliceL 80 0 256 sp_C_1_Bm_3), (sliceL 80 0 256 sp_C_2_Bp_3, sliceL 80 0 256 sp_C_2_Bm_3), (sliceL 80 0 256 sp_C_3_Bp_3, sliceL 80 0 256 sp_C_3_Bm_3), (sliceL 80 0 256 sp_C_4_Bp_3, sliceL 80 0 256 sp_C_4_Bm_3), (sliceL 80 0 256 sp_C_5_Bp_3, sliceL 80 0 256 sp_C_5_Bm_3), (sliceL 80 0 256 sp_C_6_Bp_3, sliceL 80 0 256 sp_C_6_Bm_3)] (by norm_num) (fun pm hpm => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hpm
      rcases hpm with rfl | rfl | rfl | rfl | rfl | rfl
      · exact fun m => ⟨lane_sliceL_lt (fun k _ => (sp_C_1_B_bd 3 _).1) m, lane_sliceL_lt (fun k _ => (sp_C_1_B_bd 3 _).2) m⟩
      · exact fun m => ⟨lane_sliceL_lt (fun k _ => (sp_C_2_B_bd 3 _).1) m, lane_sliceL_lt (fun k _ => (sp_C_2_B_bd 3 _).2) m⟩
      · exact fun m => ⟨lane_sliceL_lt (fun k _ => (sp_C_3_B_bd 3 _).1) m, lane_sliceL_lt (fun k _ => (sp_C_3_B_bd 3 _).2) m⟩
      · exact fun m => ⟨lane_sliceL_lt (fun k _ => (sp_C_4_B_bd 3 _).1) m, lane_sliceL_lt (fun k _ => (sp_C_4_B_bd 3 _).2) m⟩
      · exact fun m => ⟨lane_sliceL_lt (fun k _ => (sp_C_5_B_bd 3 _).1) m, lane_sliceL_lt (fun k _ => (sp_C_5_B_bd 3 _).2) m⟩
      · exact fun m => ⟨lane_sliceL_lt (fun k _ => (sp_C_6_B_bd 3 _).1) m, lane_sliceL_lt (fun k _ => (sp_C_6_B_bd 3 _).2) m⟩) t
    have heq : (laneInt 80 (zone_C_0_bs.getD 3 (0, 0)).1 (zone_C_0_bs.getD 3 (0, 0)).2 t : ℝ) = (([(sliceL 80 0 256 sp_C_1_Bp_3, sliceL 80 0 256 sp_C_1_Bm_3), (sliceL 80 0 256 sp_C_2_Bp_3, sliceL 80 0 256 sp_C_2_Bm_3), (sliceL 80 0 256 sp_C_3_Bp_3, sliceL 80 0 256 sp_C_3_Bm_3), (sliceL 80 0 256 sp_C_4_Bp_3, sliceL 80 0 256 sp_C_4_Bm_3), (sliceL 80 0 256 sp_C_5_Bp_3, sliceL 80 0 256 sp_C_5_Bm_3), (sliceL 80 0 256 sp_C_6_Bp_3, sliceL 80 0 256 sp_C_6_Bm_3)].map fun pm => laneInt 80 pm.1 pm.2 t).sum : ℝ) := by change (laneInt 80 z_C_0_bp_3 z_C_0_bm_3 t : ℝ) = _; rw [z_C_0_bp_3_eq, z_C_0_bm_3_eq]; exact_mod_cast hsl
    rw [heq]; simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, Int.cast_add, laneInt_sliceL 80 0 256 _ _ t _ht, show 0 + t = j - 2048 by omega, sp_C_1_BpFn, sp_C_1_BmFn, sp_C_2_BpFn, sp_C_2_BmFn, sp_C_3_BpFn, sp_C_3_BmFn, sp_C_4_BpFn, sp_C_4_BmFn, sp_C_5_BpFn, sp_C_5_BmFn, sp_C_6_BpFn, sp_C_6_BmFn]; norm_num; ring
  | 4 =>
    have hsl := sum_list_laneInt (W := 80) (B := 74) (by omega) [(sliceL 80 0 256 sp_C_1_Bp_4, sliceL 80 0 256 sp_C_1_Bm_4), (sliceL 80 0 256 sp_C_2_Bp_4, sliceL 80 0 256 sp_C_2_Bm_4), (sliceL 80 0 256 sp_C_3_Bp_4, sliceL 80 0 256 sp_C_3_Bm_4), (sliceL 80 0 256 sp_C_4_Bp_4, sliceL 80 0 256 sp_C_4_Bm_4), (sliceL 80 0 256 sp_C_5_Bp_4, sliceL 80 0 256 sp_C_5_Bm_4), (sliceL 80 0 256 sp_C_6_Bp_4, sliceL 80 0 256 sp_C_6_Bm_4)] (by norm_num) (fun pm hpm => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hpm
      rcases hpm with rfl | rfl | rfl | rfl | rfl | rfl
      · exact fun m => ⟨lane_sliceL_lt (fun k _ => (sp_C_1_B_bd 4 _).1) m, lane_sliceL_lt (fun k _ => (sp_C_1_B_bd 4 _).2) m⟩
      · exact fun m => ⟨lane_sliceL_lt (fun k _ => (sp_C_2_B_bd 4 _).1) m, lane_sliceL_lt (fun k _ => (sp_C_2_B_bd 4 _).2) m⟩
      · exact fun m => ⟨lane_sliceL_lt (fun k _ => (sp_C_3_B_bd 4 _).1) m, lane_sliceL_lt (fun k _ => (sp_C_3_B_bd 4 _).2) m⟩
      · exact fun m => ⟨lane_sliceL_lt (fun k _ => (sp_C_4_B_bd 4 _).1) m, lane_sliceL_lt (fun k _ => (sp_C_4_B_bd 4 _).2) m⟩
      · exact fun m => ⟨lane_sliceL_lt (fun k _ => (sp_C_5_B_bd 4 _).1) m, lane_sliceL_lt (fun k _ => (sp_C_5_B_bd 4 _).2) m⟩
      · exact fun m => ⟨lane_sliceL_lt (fun k _ => (sp_C_6_B_bd 4 _).1) m, lane_sliceL_lt (fun k _ => (sp_C_6_B_bd 4 _).2) m⟩) t
    have heq : (laneInt 80 (zone_C_0_bs.getD 4 (0, 0)).1 (zone_C_0_bs.getD 4 (0, 0)).2 t : ℝ) = (([(sliceL 80 0 256 sp_C_1_Bp_4, sliceL 80 0 256 sp_C_1_Bm_4), (sliceL 80 0 256 sp_C_2_Bp_4, sliceL 80 0 256 sp_C_2_Bm_4), (sliceL 80 0 256 sp_C_3_Bp_4, sliceL 80 0 256 sp_C_3_Bm_4), (sliceL 80 0 256 sp_C_4_Bp_4, sliceL 80 0 256 sp_C_4_Bm_4), (sliceL 80 0 256 sp_C_5_Bp_4, sliceL 80 0 256 sp_C_5_Bm_4), (sliceL 80 0 256 sp_C_6_Bp_4, sliceL 80 0 256 sp_C_6_Bm_4)].map fun pm => laneInt 80 pm.1 pm.2 t).sum : ℝ) := by change (laneInt 80 z_C_0_bp_4 z_C_0_bm_4 t : ℝ) = _; rw [z_C_0_bp_4_eq, z_C_0_bm_4_eq]; exact_mod_cast hsl
    rw [heq]; simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, Int.cast_add, laneInt_sliceL 80 0 256 _ _ t _ht, show 0 + t = j - 2048 by omega, sp_C_1_BpFn, sp_C_1_BmFn, sp_C_2_BpFn, sp_C_2_BmFn, sp_C_3_BpFn, sp_C_3_BmFn, sp_C_4_BpFn, sp_C_4_BmFn, sp_C_5_BpFn, sp_C_5_BmFn, sp_C_6_BpFn, sp_C_6_BmFn]; norm_num; ring
  | 5 =>
    have hsl := sum_list_laneInt (W := 80) (B := 74) (by omega) [(sliceL 80 0 256 sp_C_1_Bp_5, sliceL 80 0 256 sp_C_1_Bm_5), (sliceL 80 0 256 sp_C_2_Bp_5, sliceL 80 0 256 sp_C_2_Bm_5), (sliceL 80 0 256 sp_C_3_Bp_5, sliceL 80 0 256 sp_C_3_Bm_5), (sliceL 80 0 256 sp_C_4_Bp_5, sliceL 80 0 256 sp_C_4_Bm_5), (sliceL 80 0 256 sp_C_5_Bp_5, sliceL 80 0 256 sp_C_5_Bm_5), (sliceL 80 0 256 sp_C_6_Bp_5, sliceL 80 0 256 sp_C_6_Bm_5)] (by norm_num) (fun pm hpm => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hpm
      rcases hpm with rfl | rfl | rfl | rfl | rfl | rfl
      · exact fun m => ⟨lane_sliceL_lt (fun k _ => (sp_C_1_B_bd 5 _).1) m, lane_sliceL_lt (fun k _ => (sp_C_1_B_bd 5 _).2) m⟩
      · exact fun m => ⟨lane_sliceL_lt (fun k _ => (sp_C_2_B_bd 5 _).1) m, lane_sliceL_lt (fun k _ => (sp_C_2_B_bd 5 _).2) m⟩
      · exact fun m => ⟨lane_sliceL_lt (fun k _ => (sp_C_3_B_bd 5 _).1) m, lane_sliceL_lt (fun k _ => (sp_C_3_B_bd 5 _).2) m⟩
      · exact fun m => ⟨lane_sliceL_lt (fun k _ => (sp_C_4_B_bd 5 _).1) m, lane_sliceL_lt (fun k _ => (sp_C_4_B_bd 5 _).2) m⟩
      · exact fun m => ⟨lane_sliceL_lt (fun k _ => (sp_C_5_B_bd 5 _).1) m, lane_sliceL_lt (fun k _ => (sp_C_5_B_bd 5 _).2) m⟩
      · exact fun m => ⟨lane_sliceL_lt (fun k _ => (sp_C_6_B_bd 5 _).1) m, lane_sliceL_lt (fun k _ => (sp_C_6_B_bd 5 _).2) m⟩) t
    have heq : (laneInt 80 (zone_C_0_bs.getD 5 (0, 0)).1 (zone_C_0_bs.getD 5 (0, 0)).2 t : ℝ) = (([(sliceL 80 0 256 sp_C_1_Bp_5, sliceL 80 0 256 sp_C_1_Bm_5), (sliceL 80 0 256 sp_C_2_Bp_5, sliceL 80 0 256 sp_C_2_Bm_5), (sliceL 80 0 256 sp_C_3_Bp_5, sliceL 80 0 256 sp_C_3_Bm_5), (sliceL 80 0 256 sp_C_4_Bp_5, sliceL 80 0 256 sp_C_4_Bm_5), (sliceL 80 0 256 sp_C_5_Bp_5, sliceL 80 0 256 sp_C_5_Bm_5), (sliceL 80 0 256 sp_C_6_Bp_5, sliceL 80 0 256 sp_C_6_Bm_5)].map fun pm => laneInt 80 pm.1 pm.2 t).sum : ℝ) := by change (laneInt 80 z_C_0_bp_5 z_C_0_bm_5 t : ℝ) = _; rw [z_C_0_bp_5_eq, z_C_0_bm_5_eq]; exact_mod_cast hsl
    rw [heq]; simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, Int.cast_add, laneInt_sliceL 80 0 256 _ _ t _ht, show 0 + t = j - 2048 by omega, sp_C_1_BpFn, sp_C_1_BmFn, sp_C_2_BpFn, sp_C_2_BmFn, sp_C_3_BpFn, sp_C_3_BmFn, sp_C_4_BpFn, sp_C_4_BmFn, sp_C_5_BpFn, sp_C_5_BmFn, sp_C_6_BpFn, sp_C_6_BmFn]; norm_num; ring
  | 6 =>
    have hsl := sum_list_laneInt (W := 80) (B := 74) (by omega) [(sliceL 80 0 256 sp_C_1_Bp_6, sliceL 80 0 256 sp_C_1_Bm_6), (sliceL 80 0 256 sp_C_2_Bp_6, sliceL 80 0 256 sp_C_2_Bm_6), (sliceL 80 0 256 sp_C_3_Bp_6, sliceL 80 0 256 sp_C_3_Bm_6), (sliceL 80 0 256 sp_C_4_Bp_6, sliceL 80 0 256 sp_C_4_Bm_6), (sliceL 80 0 256 sp_C_5_Bp_6, sliceL 80 0 256 sp_C_5_Bm_6), (sliceL 80 0 256 sp_C_6_Bp_6, sliceL 80 0 256 sp_C_6_Bm_6)] (by norm_num) (fun pm hpm => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hpm
      rcases hpm with rfl | rfl | rfl | rfl | rfl | rfl
      · exact fun m => ⟨lane_sliceL_lt (fun k _ => (sp_C_1_B_bd 6 _).1) m, lane_sliceL_lt (fun k _ => (sp_C_1_B_bd 6 _).2) m⟩
      · exact fun m => ⟨lane_sliceL_lt (fun k _ => (sp_C_2_B_bd 6 _).1) m, lane_sliceL_lt (fun k _ => (sp_C_2_B_bd 6 _).2) m⟩
      · exact fun m => ⟨lane_sliceL_lt (fun k _ => (sp_C_3_B_bd 6 _).1) m, lane_sliceL_lt (fun k _ => (sp_C_3_B_bd 6 _).2) m⟩
      · exact fun m => ⟨lane_sliceL_lt (fun k _ => (sp_C_4_B_bd 6 _).1) m, lane_sliceL_lt (fun k _ => (sp_C_4_B_bd 6 _).2) m⟩
      · exact fun m => ⟨lane_sliceL_lt (fun k _ => (sp_C_5_B_bd 6 _).1) m, lane_sliceL_lt (fun k _ => (sp_C_5_B_bd 6 _).2) m⟩
      · exact fun m => ⟨lane_sliceL_lt (fun k _ => (sp_C_6_B_bd 6 _).1) m, lane_sliceL_lt (fun k _ => (sp_C_6_B_bd 6 _).2) m⟩) t
    have heq : (laneInt 80 (zone_C_0_bs.getD 6 (0, 0)).1 (zone_C_0_bs.getD 6 (0, 0)).2 t : ℝ) = (([(sliceL 80 0 256 sp_C_1_Bp_6, sliceL 80 0 256 sp_C_1_Bm_6), (sliceL 80 0 256 sp_C_2_Bp_6, sliceL 80 0 256 sp_C_2_Bm_6), (sliceL 80 0 256 sp_C_3_Bp_6, sliceL 80 0 256 sp_C_3_Bm_6), (sliceL 80 0 256 sp_C_4_Bp_6, sliceL 80 0 256 sp_C_4_Bm_6), (sliceL 80 0 256 sp_C_5_Bp_6, sliceL 80 0 256 sp_C_5_Bm_6), (sliceL 80 0 256 sp_C_6_Bp_6, sliceL 80 0 256 sp_C_6_Bm_6)].map fun pm => laneInt 80 pm.1 pm.2 t).sum : ℝ) := by change (laneInt 80 z_C_0_bp_6 z_C_0_bm_6 t : ℝ) = _; rw [z_C_0_bp_6_eq, z_C_0_bm_6_eq]; exact_mod_cast hsl
    rw [heq]; simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, Int.cast_add, laneInt_sliceL 80 0 256 _ _ t _ht, show 0 + t = j - 2048 by omega, sp_C_1_BpFn, sp_C_1_BmFn, sp_C_2_BpFn, sp_C_2_BmFn, sp_C_3_BpFn, sp_C_3_BmFn, sp_C_4_BpFn, sp_C_4_BmFn, sp_C_5_BpFn, sp_C_5_BmFn, sp_C_6_BpFn, sp_C_6_BmFn]; norm_num; ring
  | 7 =>
    have hsl := sum_list_laneInt (W := 80) (B := 74) (by omega) [(sliceL 80 0 256 sp_C_1_Bp_7, sliceL 80 0 256 sp_C_1_Bm_7), (sliceL 80 0 256 sp_C_2_Bp_7, sliceL 80 0 256 sp_C_2_Bm_7), (sliceL 80 0 256 sp_C_3_Bp_7, sliceL 80 0 256 sp_C_3_Bm_7), (sliceL 80 0 256 sp_C_4_Bp_7, sliceL 80 0 256 sp_C_4_Bm_7), (sliceL 80 0 256 sp_C_5_Bp_7, sliceL 80 0 256 sp_C_5_Bm_7), (sliceL 80 0 256 sp_C_6_Bp_7, sliceL 80 0 256 sp_C_6_Bm_7)] (by norm_num) (fun pm hpm => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hpm
      rcases hpm with rfl | rfl | rfl | rfl | rfl | rfl
      · exact fun m => ⟨lane_sliceL_lt (fun k _ => (sp_C_1_B_bd 7 _).1) m, lane_sliceL_lt (fun k _ => (sp_C_1_B_bd 7 _).2) m⟩
      · exact fun m => ⟨lane_sliceL_lt (fun k _ => (sp_C_2_B_bd 7 _).1) m, lane_sliceL_lt (fun k _ => (sp_C_2_B_bd 7 _).2) m⟩
      · exact fun m => ⟨lane_sliceL_lt (fun k _ => (sp_C_3_B_bd 7 _).1) m, lane_sliceL_lt (fun k _ => (sp_C_3_B_bd 7 _).2) m⟩
      · exact fun m => ⟨lane_sliceL_lt (fun k _ => (sp_C_4_B_bd 7 _).1) m, lane_sliceL_lt (fun k _ => (sp_C_4_B_bd 7 _).2) m⟩
      · exact fun m => ⟨lane_sliceL_lt (fun k _ => (sp_C_5_B_bd 7 _).1) m, lane_sliceL_lt (fun k _ => (sp_C_5_B_bd 7 _).2) m⟩
      · exact fun m => ⟨lane_sliceL_lt (fun k _ => (sp_C_6_B_bd 7 _).1) m, lane_sliceL_lt (fun k _ => (sp_C_6_B_bd 7 _).2) m⟩) t
    have heq : (laneInt 80 (zone_C_0_bs.getD 7 (0, 0)).1 (zone_C_0_bs.getD 7 (0, 0)).2 t : ℝ) = (([(sliceL 80 0 256 sp_C_1_Bp_7, sliceL 80 0 256 sp_C_1_Bm_7), (sliceL 80 0 256 sp_C_2_Bp_7, sliceL 80 0 256 sp_C_2_Bm_7), (sliceL 80 0 256 sp_C_3_Bp_7, sliceL 80 0 256 sp_C_3_Bm_7), (sliceL 80 0 256 sp_C_4_Bp_7, sliceL 80 0 256 sp_C_4_Bm_7), (sliceL 80 0 256 sp_C_5_Bp_7, sliceL 80 0 256 sp_C_5_Bm_7), (sliceL 80 0 256 sp_C_6_Bp_7, sliceL 80 0 256 sp_C_6_Bm_7)].map fun pm => laneInt 80 pm.1 pm.2 t).sum : ℝ) := by change (laneInt 80 z_C_0_bp_7 z_C_0_bm_7 t : ℝ) = _; rw [z_C_0_bp_7_eq, z_C_0_bm_7_eq]; exact_mod_cast hsl
    rw [heq]; simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, Int.cast_add, laneInt_sliceL 80 0 256 _ _ t _ht, show 0 + t = j - 2048 by omega, sp_C_1_BpFn, sp_C_1_BmFn, sp_C_2_BpFn, sp_C_2_BmFn, sp_C_3_BpFn, sp_C_3_BmFn, sp_C_4_BpFn, sp_C_4_BmFn, sp_C_5_BpFn, sp_C_5_BmFn, sp_C_6_BpFn, sp_C_6_BmFn]; norm_num; ring
  | 8 =>
    have hsl := sum_list_laneInt (W := 80) (B := 74) (by omega) [(sliceL 80 0 256 sp_C_1_Bp_8, sliceL 80 0 256 sp_C_1_Bm_8), (sliceL 80 0 256 sp_C_2_Bp_8, sliceL 80 0 256 sp_C_2_Bm_8), (sliceL 80 0 256 sp_C_3_Bp_8, sliceL 80 0 256 sp_C_3_Bm_8), (sliceL 80 0 256 sp_C_4_Bp_8, sliceL 80 0 256 sp_C_4_Bm_8), (sliceL 80 0 256 sp_C_5_Bp_8, sliceL 80 0 256 sp_C_5_Bm_8), (sliceL 80 0 256 sp_C_6_Bp_8, sliceL 80 0 256 sp_C_6_Bm_8)] (by norm_num) (fun pm hpm => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hpm
      rcases hpm with rfl | rfl | rfl | rfl | rfl | rfl
      · exact fun m => ⟨lane_sliceL_lt (fun k _ => (sp_C_1_B_bd 8 _).1) m, lane_sliceL_lt (fun k _ => (sp_C_1_B_bd 8 _).2) m⟩
      · exact fun m => ⟨lane_sliceL_lt (fun k _ => (sp_C_2_B_bd 8 _).1) m, lane_sliceL_lt (fun k _ => (sp_C_2_B_bd 8 _).2) m⟩
      · exact fun m => ⟨lane_sliceL_lt (fun k _ => (sp_C_3_B_bd 8 _).1) m, lane_sliceL_lt (fun k _ => (sp_C_3_B_bd 8 _).2) m⟩
      · exact fun m => ⟨lane_sliceL_lt (fun k _ => (sp_C_4_B_bd 8 _).1) m, lane_sliceL_lt (fun k _ => (sp_C_4_B_bd 8 _).2) m⟩
      · exact fun m => ⟨lane_sliceL_lt (fun k _ => (sp_C_5_B_bd 8 _).1) m, lane_sliceL_lt (fun k _ => (sp_C_5_B_bd 8 _).2) m⟩
      · exact fun m => ⟨lane_sliceL_lt (fun k _ => (sp_C_6_B_bd 8 _).1) m, lane_sliceL_lt (fun k _ => (sp_C_6_B_bd 8 _).2) m⟩) t
    have heq : (laneInt 80 (zone_C_0_bs.getD 8 (0, 0)).1 (zone_C_0_bs.getD 8 (0, 0)).2 t : ℝ) = (([(sliceL 80 0 256 sp_C_1_Bp_8, sliceL 80 0 256 sp_C_1_Bm_8), (sliceL 80 0 256 sp_C_2_Bp_8, sliceL 80 0 256 sp_C_2_Bm_8), (sliceL 80 0 256 sp_C_3_Bp_8, sliceL 80 0 256 sp_C_3_Bm_8), (sliceL 80 0 256 sp_C_4_Bp_8, sliceL 80 0 256 sp_C_4_Bm_8), (sliceL 80 0 256 sp_C_5_Bp_8, sliceL 80 0 256 sp_C_5_Bm_8), (sliceL 80 0 256 sp_C_6_Bp_8, sliceL 80 0 256 sp_C_6_Bm_8)].map fun pm => laneInt 80 pm.1 pm.2 t).sum : ℝ) := by change (laneInt 80 z_C_0_bp_8 z_C_0_bm_8 t : ℝ) = _; rw [z_C_0_bp_8_eq, z_C_0_bm_8_eq]; exact_mod_cast hsl
    rw [heq]; simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, Int.cast_add, laneInt_sliceL 80 0 256 _ _ t _ht, show 0 + t = j - 2048 by omega, sp_C_1_BpFn, sp_C_1_BmFn, sp_C_2_BpFn, sp_C_2_BmFn, sp_C_3_BpFn, sp_C_3_BmFn, sp_C_4_BpFn, sp_C_4_BmFn, sp_C_5_BpFn, sp_C_5_BmFn, sp_C_6_BpFn, sp_C_6_BmFn]; norm_num; ring
  | 9 =>
    have hsl := sum_list_laneInt (W := 80) (B := 74) (by omega) [(sliceL 80 0 256 sp_C_2_Bp_9, sliceL 80 0 256 sp_C_2_Bm_9), (sliceL 80 0 256 sp_C_3_Bp_9, sliceL 80 0 256 sp_C_3_Bm_9), (sliceL 80 0 256 sp_C_4_Bp_9, sliceL 80 0 256 sp_C_4_Bm_9), (sliceL 80 0 256 sp_C_5_Bp_9, sliceL 80 0 256 sp_C_5_Bm_9), (sliceL 80 0 256 sp_C_6_Bp_9, sliceL 80 0 256 sp_C_6_Bm_9)] (by norm_num) (fun pm hpm => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hpm
      rcases hpm with rfl | rfl | rfl | rfl | rfl
      · exact fun m => ⟨lane_sliceL_lt (fun k _ => (sp_C_2_B_bd 9 _).1) m, lane_sliceL_lt (fun k _ => (sp_C_2_B_bd 9 _).2) m⟩
      · exact fun m => ⟨lane_sliceL_lt (fun k _ => (sp_C_3_B_bd 9 _).1) m, lane_sliceL_lt (fun k _ => (sp_C_3_B_bd 9 _).2) m⟩
      · exact fun m => ⟨lane_sliceL_lt (fun k _ => (sp_C_4_B_bd 9 _).1) m, lane_sliceL_lt (fun k _ => (sp_C_4_B_bd 9 _).2) m⟩
      · exact fun m => ⟨lane_sliceL_lt (fun k _ => (sp_C_5_B_bd 9 _).1) m, lane_sliceL_lt (fun k _ => (sp_C_5_B_bd 9 _).2) m⟩
      · exact fun m => ⟨lane_sliceL_lt (fun k _ => (sp_C_6_B_bd 9 _).1) m, lane_sliceL_lt (fun k _ => (sp_C_6_B_bd 9 _).2) m⟩) t
    have heq : (laneInt 80 (zone_C_0_bs.getD 9 (0, 0)).1 (zone_C_0_bs.getD 9 (0, 0)).2 t : ℝ) = (([(sliceL 80 0 256 sp_C_2_Bp_9, sliceL 80 0 256 sp_C_2_Bm_9), (sliceL 80 0 256 sp_C_3_Bp_9, sliceL 80 0 256 sp_C_3_Bm_9), (sliceL 80 0 256 sp_C_4_Bp_9, sliceL 80 0 256 sp_C_4_Bm_9), (sliceL 80 0 256 sp_C_5_Bp_9, sliceL 80 0 256 sp_C_5_Bm_9), (sliceL 80 0 256 sp_C_6_Bp_9, sliceL 80 0 256 sp_C_6_Bm_9)].map fun pm => laneInt 80 pm.1 pm.2 t).sum : ℝ) := by change (laneInt 80 z_C_0_bp_9 z_C_0_bm_9 t : ℝ) = _; rw [z_C_0_bp_9_eq, z_C_0_bm_9_eq]; exact_mod_cast hsl
    rw [heq]; simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, Int.cast_add, laneInt_sliceL 80 0 256 _ _ t _ht, show 0 + t = j - 2048 by omega, sp_C_2_BpFn, sp_C_2_BmFn, sp_C_3_BpFn, sp_C_3_BmFn, sp_C_4_BpFn, sp_C_4_BmFn, sp_C_5_BpFn, sp_C_5_BmFn, sp_C_6_BpFn, sp_C_6_BmFn]; norm_num; ring
  | 10 =>
    have hsl := sum_list_laneInt (W := 80) (B := 74) (by omega) [(sliceL 80 0 256 sp_C_3_Bp_10, sliceL 80 0 256 sp_C_3_Bm_10), (sliceL 80 0 256 sp_C_4_Bp_10, sliceL 80 0 256 sp_C_4_Bm_10), (sliceL 80 0 256 sp_C_5_Bp_10, sliceL 80 0 256 sp_C_5_Bm_10), (sliceL 80 0 256 sp_C_6_Bp_10, sliceL 80 0 256 sp_C_6_Bm_10)] (by norm_num) (fun pm hpm => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hpm
      rcases hpm with rfl | rfl | rfl | rfl
      · exact fun m => ⟨lane_sliceL_lt (fun k _ => (sp_C_3_B_bd 10 _).1) m, lane_sliceL_lt (fun k _ => (sp_C_3_B_bd 10 _).2) m⟩
      · exact fun m => ⟨lane_sliceL_lt (fun k _ => (sp_C_4_B_bd 10 _).1) m, lane_sliceL_lt (fun k _ => (sp_C_4_B_bd 10 _).2) m⟩
      · exact fun m => ⟨lane_sliceL_lt (fun k _ => (sp_C_5_B_bd 10 _).1) m, lane_sliceL_lt (fun k _ => (sp_C_5_B_bd 10 _).2) m⟩
      · exact fun m => ⟨lane_sliceL_lt (fun k _ => (sp_C_6_B_bd 10 _).1) m, lane_sliceL_lt (fun k _ => (sp_C_6_B_bd 10 _).2) m⟩) t
    have heq : (laneInt 80 (zone_C_0_bs.getD 10 (0, 0)).1 (zone_C_0_bs.getD 10 (0, 0)).2 t : ℝ) = (([(sliceL 80 0 256 sp_C_3_Bp_10, sliceL 80 0 256 sp_C_3_Bm_10), (sliceL 80 0 256 sp_C_4_Bp_10, sliceL 80 0 256 sp_C_4_Bm_10), (sliceL 80 0 256 sp_C_5_Bp_10, sliceL 80 0 256 sp_C_5_Bm_10), (sliceL 80 0 256 sp_C_6_Bp_10, sliceL 80 0 256 sp_C_6_Bm_10)].map fun pm => laneInt 80 pm.1 pm.2 t).sum : ℝ) := by change (laneInt 80 z_C_0_bp_10 z_C_0_bm_10 t : ℝ) = _; rw [z_C_0_bp_10_eq, z_C_0_bm_10_eq]; exact_mod_cast hsl
    rw [heq]; simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, Int.cast_add, laneInt_sliceL 80 0 256 _ _ t _ht, show 0 + t = j - 2048 by omega, sp_C_3_BpFn, sp_C_3_BmFn, sp_C_4_BpFn, sp_C_4_BmFn, sp_C_5_BpFn, sp_C_5_BmFn, sp_C_6_BpFn, sp_C_6_BmFn]; norm_num; ring
  | 11 =>
    have hsl := sum_list_laneInt (W := 80) (B := 74) (by omega) [(sliceL 80 0 256 sp_C_3_Bp_11, sliceL 80 0 256 sp_C_3_Bm_11), (sliceL 80 0 256 sp_C_4_Bp_11, sliceL 80 0 256 sp_C_4_Bm_11), (sliceL 80 0 256 sp_C_5_Bp_11, sliceL 80 0 256 sp_C_5_Bm_11), (sliceL 80 0 256 sp_C_6_Bp_11, sliceL 80 0 256 sp_C_6_Bm_11)] (by norm_num) (fun pm hpm => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hpm
      rcases hpm with rfl | rfl | rfl | rfl
      · exact fun m => ⟨lane_sliceL_lt (fun k _ => (sp_C_3_B_bd 11 _).1) m, lane_sliceL_lt (fun k _ => (sp_C_3_B_bd 11 _).2) m⟩
      · exact fun m => ⟨lane_sliceL_lt (fun k _ => (sp_C_4_B_bd 11 _).1) m, lane_sliceL_lt (fun k _ => (sp_C_4_B_bd 11 _).2) m⟩
      · exact fun m => ⟨lane_sliceL_lt (fun k _ => (sp_C_5_B_bd 11 _).1) m, lane_sliceL_lt (fun k _ => (sp_C_5_B_bd 11 _).2) m⟩
      · exact fun m => ⟨lane_sliceL_lt (fun k _ => (sp_C_6_B_bd 11 _).1) m, lane_sliceL_lt (fun k _ => (sp_C_6_B_bd 11 _).2) m⟩) t
    have heq : (laneInt 80 (zone_C_0_bs.getD 11 (0, 0)).1 (zone_C_0_bs.getD 11 (0, 0)).2 t : ℝ) = (([(sliceL 80 0 256 sp_C_3_Bp_11, sliceL 80 0 256 sp_C_3_Bm_11), (sliceL 80 0 256 sp_C_4_Bp_11, sliceL 80 0 256 sp_C_4_Bm_11), (sliceL 80 0 256 sp_C_5_Bp_11, sliceL 80 0 256 sp_C_5_Bm_11), (sliceL 80 0 256 sp_C_6_Bp_11, sliceL 80 0 256 sp_C_6_Bm_11)].map fun pm => laneInt 80 pm.1 pm.2 t).sum : ℝ) := by change (laneInt 80 z_C_0_bp_11 z_C_0_bm_11 t : ℝ) = _; rw [z_C_0_bp_11_eq, z_C_0_bm_11_eq]; exact_mod_cast hsl
    rw [heq]; simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, Int.cast_add, laneInt_sliceL 80 0 256 _ _ t _ht, show 0 + t = j - 2048 by omega, sp_C_3_BpFn, sp_C_3_BmFn, sp_C_4_BpFn, sp_C_4_BmFn, sp_C_5_BpFn, sp_C_5_BmFn, sp_C_6_BpFn, sp_C_6_BmFn]; norm_num; ring
  | 12 =>
    have hsl := sum_list_laneInt (W := 80) (B := 74) (by omega) [(sliceL 80 0 256 sp_C_4_Bp_12, sliceL 80 0 256 sp_C_4_Bm_12), (sliceL 80 0 256 sp_C_5_Bp_12, sliceL 80 0 256 sp_C_5_Bm_12), (sliceL 80 0 256 sp_C_6_Bp_12, sliceL 80 0 256 sp_C_6_Bm_12)] (by norm_num) (fun pm hpm => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hpm
      rcases hpm with rfl | rfl | rfl
      · exact fun m => ⟨lane_sliceL_lt (fun k _ => (sp_C_4_B_bd 12 _).1) m, lane_sliceL_lt (fun k _ => (sp_C_4_B_bd 12 _).2) m⟩
      · exact fun m => ⟨lane_sliceL_lt (fun k _ => (sp_C_5_B_bd 12 _).1) m, lane_sliceL_lt (fun k _ => (sp_C_5_B_bd 12 _).2) m⟩
      · exact fun m => ⟨lane_sliceL_lt (fun k _ => (sp_C_6_B_bd 12 _).1) m, lane_sliceL_lt (fun k _ => (sp_C_6_B_bd 12 _).2) m⟩) t
    have heq : (laneInt 80 (zone_C_0_bs.getD 12 (0, 0)).1 (zone_C_0_bs.getD 12 (0, 0)).2 t : ℝ) = (([(sliceL 80 0 256 sp_C_4_Bp_12, sliceL 80 0 256 sp_C_4_Bm_12), (sliceL 80 0 256 sp_C_5_Bp_12, sliceL 80 0 256 sp_C_5_Bm_12), (sliceL 80 0 256 sp_C_6_Bp_12, sliceL 80 0 256 sp_C_6_Bm_12)].map fun pm => laneInt 80 pm.1 pm.2 t).sum : ℝ) := by change (laneInt 80 z_C_0_bp_12 z_C_0_bm_12 t : ℝ) = _; rw [z_C_0_bp_12_eq, z_C_0_bm_12_eq]; exact_mod_cast hsl
    rw [heq]; simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, Int.cast_add, laneInt_sliceL 80 0 256 _ _ t _ht, show 0 + t = j - 2048 by omega, sp_C_4_BpFn, sp_C_4_BmFn, sp_C_5_BpFn, sp_C_5_BmFn, sp_C_6_BpFn, sp_C_6_BmFn]; norm_num; ring
  | 13 =>
    have hsl := sum_list_laneInt (W := 80) (B := 74) (by omega) [(sliceL 80 0 256 sp_C_5_Bp_13, sliceL 80 0 256 sp_C_5_Bm_13), (sliceL 80 0 256 sp_C_6_Bp_13, sliceL 80 0 256 sp_C_6_Bm_13)] (by norm_num) (fun pm hpm => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hpm
      rcases hpm with rfl | rfl
      · exact fun m => ⟨lane_sliceL_lt (fun k _ => (sp_C_5_B_bd 13 _).1) m, lane_sliceL_lt (fun k _ => (sp_C_5_B_bd 13 _).2) m⟩
      · exact fun m => ⟨lane_sliceL_lt (fun k _ => (sp_C_6_B_bd 13 _).1) m, lane_sliceL_lt (fun k _ => (sp_C_6_B_bd 13 _).2) m⟩) t
    have heq : (laneInt 80 (zone_C_0_bs.getD 13 (0, 0)).1 (zone_C_0_bs.getD 13 (0, 0)).2 t : ℝ) = (([(sliceL 80 0 256 sp_C_5_Bp_13, sliceL 80 0 256 sp_C_5_Bm_13), (sliceL 80 0 256 sp_C_6_Bp_13, sliceL 80 0 256 sp_C_6_Bm_13)].map fun pm => laneInt 80 pm.1 pm.2 t).sum : ℝ) := by change (laneInt 80 z_C_0_bp_13 z_C_0_bm_13 t : ℝ) = _; rw [z_C_0_bp_13_eq, z_C_0_bm_13_eq]; exact_mod_cast hsl
    rw [heq]; simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, Int.cast_add, laneInt_sliceL 80 0 256 _ _ t _ht, show 0 + t = j - 2048 by omega, sp_C_5_BpFn, sp_C_5_BmFn, sp_C_6_BpFn, sp_C_6_BmFn]; norm_num
  | 14 =>
    have hsl := sum_list_laneInt (W := 80) (B := 74) (by omega) [(sliceL 80 0 256 sp_C_5_Bp_14, sliceL 80 0 256 sp_C_5_Bm_14), (sliceL 80 0 256 sp_C_6_Bp_14, sliceL 80 0 256 sp_C_6_Bm_14)] (by norm_num) (fun pm hpm => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hpm
      rcases hpm with rfl | rfl
      · exact fun m => ⟨lane_sliceL_lt (fun k _ => (sp_C_5_B_bd 14 _).1) m, lane_sliceL_lt (fun k _ => (sp_C_5_B_bd 14 _).2) m⟩
      · exact fun m => ⟨lane_sliceL_lt (fun k _ => (sp_C_6_B_bd 14 _).1) m, lane_sliceL_lt (fun k _ => (sp_C_6_B_bd 14 _).2) m⟩) t
    have heq : (laneInt 80 (zone_C_0_bs.getD 14 (0, 0)).1 (zone_C_0_bs.getD 14 (0, 0)).2 t : ℝ) = (([(sliceL 80 0 256 sp_C_5_Bp_14, sliceL 80 0 256 sp_C_5_Bm_14), (sliceL 80 0 256 sp_C_6_Bp_14, sliceL 80 0 256 sp_C_6_Bm_14)].map fun pm => laneInt 80 pm.1 pm.2 t).sum : ℝ) := by change (laneInt 80 z_C_0_bp_14 z_C_0_bm_14 t : ℝ) = _; rw [z_C_0_bp_14_eq, z_C_0_bm_14_eq]; exact_mod_cast hsl
    rw [heq]; simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, Int.cast_add, laneInt_sliceL 80 0 256 _ _ t _ht, show 0 + t = j - 2048 by omega, sp_C_5_BpFn, sp_C_5_BmFn, sp_C_6_BpFn, sp_C_6_BmFn]; norm_num
  | _ + 15 => omega

lemma shard_C_0 : ∀ y : ℝ, (2 * (2048 : ℝ) - 1) / (2 * 32) ≤ y → y ≤ (2 * (2304 : ℝ) - 1) / (2 * 32) → 0 < gsum allTriples y := by
  refine grid_cover_pos (Q := 32) (j0 := 2048) (j1 := 2304) (by omega) (by omega) fun j hj1 hj2 u hu => ?_
  set t := j - 2048 with ht_def
  have ht : t < 256 := by omega
  push_cast
  set y := (j : ℝ) / 32 + u / (2 * 32) with hy_def
  have hy_ge : (2 * (2048 : ℝ) - 1) / (2 * 32) ≤ y := by (have hjR : (2048 : ℝ) ≤ j := by exact_mod_cast hj1); rw [abs_le] at hu; dsimp [y]; linarith only [hjR, hu.1]
  have hck := checkZoneShard_sound 80 3378939767262509113522690978740 8 256 zone_C_0_bs _ zone_C_0_fs zone_C_0_ok t ht hu
  have hsum_sp := shard_C_0_sp hj1 ht ht_def
  have hlen_bs : zone_C_0_bs.length = 14 + 1 := rfl
  push_cast at hck
  simp only [hlen_bs, List.map_map, Function.comp_def, Int.cast_sum, Int.cast_mul, apply_ite Int.cast, Int.cast_zero, show (18446744073709551616 : ℝ) = 2 ^ 64 by norm_num] at hck
  rw [zone_poly_split 14 (fun i => (laneInt 80 (zone_C_0_bs.getD i (0, 0)).1 (zone_C_0_bs.getD i (0, 0)).2 t : ℝ)) _ zone_C_0_fs t u] at hck
  have hsp_rew : ∑ i ∈ range (14 + 1), (laneInt 80 (zone_C_0_bs.getD i (0, 0)).1 (zone_C_0_bs.getD i (0, 0)).2 t : ℝ) / 2 ^ 64 * u ^ i = (∑ p ∈ range (8 + 1), (laneInt 80 (sp_C_1_BpFn p) (sp_C_1_BmFn p) (j - 2048) : ℝ) / 2 ^ 64 * u ^ p) + (∑ p ∈ range (9 + 1), (laneInt 80 (sp_C_2_BpFn p) (sp_C_2_BmFn p) (j - 2048) : ℝ) / 2 ^ 64 * u ^ p) + (∑ p ∈ range (11 + 1), (laneInt 80 (sp_C_3_BpFn p) (sp_C_3_BmFn p) (j - 2048) : ℝ) / 2 ^ 64 * u ^ p) + (∑ p ∈ range (12 + 1), (laneInt 80 (sp_C_4_BpFn p) (sp_C_4_BmFn p) (j - 2048) : ℝ) / 2 ^ 64 * u ^ p) + (∑ p ∈ range (14 + 1), (laneInt 80 (sp_C_5_BpFn p) (sp_C_5_BmFn p) (j - 2048) : ℝ) / 2 ^ 64 * u ^ p) + (∑ p ∈ range (14 + 1), (laneInt 80 (sp_C_6_BpFn p) (sp_C_6_BmFn p) (j - 2048) : ℝ) / 2 ^ 64 * u ^ p) := by
    have h1 : ∀ i ∈ range (14 + 1), (laneInt 80 (zone_C_0_bs.getD i (0, 0)).1 (zone_C_0_bs.getD i (0, 0)).2 t : ℝ) / 2 ^ 64 * u ^ i = (if i < 9 then (laneInt 80 (sp_C_1_BpFn i) (sp_C_1_BmFn i) (j - 2048) : ℝ) / 2 ^ 64 * u ^ i else 0) + (if i < 10 then (laneInt 80 (sp_C_2_BpFn i) (sp_C_2_BmFn i) (j - 2048) : ℝ) / 2 ^ 64 * u ^ i else 0) + (if i < 12 then (laneInt 80 (sp_C_3_BpFn i) (sp_C_3_BmFn i) (j - 2048) : ℝ) / 2 ^ 64 * u ^ i else 0) + (if i < 13 then (laneInt 80 (sp_C_4_BpFn i) (sp_C_4_BmFn i) (j - 2048) : ℝ) / 2 ^ 64 * u ^ i else 0) + (if i < 15 then (laneInt 80 (sp_C_5_BpFn i) (sp_C_5_BmFn i) (j - 2048) : ℝ) / 2 ^ 64 * u ^ i else 0) + (if i < 15 then (laneInt 80 (sp_C_6_BpFn i) (sp_C_6_BmFn i) (j - 2048) : ℝ) / 2 ^ 64 * u ^ i else 0) := fun i hi => by rw [hsum_sp i (Finset.mem_range.mp hi)]; simp only [add_div, add_mul, ite_div, zero_div, ite_mul, zero_mul]
    rw [Finset.sum_congr rfl h1]; simp only [Finset.sum_add_distrib]
    rw [sum_range_ite_lt_C (14 + 1) (8 + 1) _ (by omega), sum_range_ite_lt_C (14 + 1) (9 + 1) _ (by omega), sum_range_ite_lt_C (14 + 1) (11 + 1) _ (by omega), sum_range_ite_lt_C (14 + 1) (12 + 1) _ (by omega), sum_range_ite_lt_C (14 + 1) (14 + 1) _ (by omega), sum_range_ite_lt_C (14 + 1) (14 + 1) _ (by omega)]
  have hg_eq := allTriples_eq_C y
  have hcTf := cT_ft_abs_le (y := y) (by linarith only [hy_ge])
  have htf_l : (0 : ℝ) ≤ ((1082747501 : ℝ) / 140737488355328) * gb (1 / 1024) 220 y := mul_nonneg (by norm_num) (by unfold gb; positivity)
  have hsp0 := sp_om_C_0 (y := y) (by linarith only [hy_ge])
  have hft0 := ft_om_C_0 (y := y) (by linarith only [hy_ge])
  have hsp1 := sp_C_1_sound (j := j) (by omega) (by omega) hu; rw [← hy_def] at hsp1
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
  simp only [zone_C_0_fs, List.map_nil, List.sum_nil, add_zero] at hck
  rw [hsp_rew] at hck
  simp only [lane_zero, Nat.cast_zero, zero_div, add_zero] at hck
  linarith only [hck, hg_eq, htf_l, (abs_le.mp hcTf).1, (abs_le.mp hsp0).1, (abs_le.mp hft0).1, (abs_le.mp hsp1).1, (abs_le.mp hft1).1, (abs_le.mp hsp2).1, (abs_le.mp hft2).1, (abs_le.mp hsp3).1, (abs_le.mp hft3).1, (abs_le.mp hsp4).1, (abs_le.mp hft4).1, (abs_le.mp hsp5).1, (abs_le.mp hft5).1, (abs_le.mp hsp6).1, (abs_le.mp hft6).1, (abs_le.mp hsp7).1, (abs_le.mp hft7).1, (abs_le.mp hsp8).1, (abs_le.mp hft8).1, (abs_le.mp hsp9).1, (abs_le.mp hft9).1, (abs_le.mp hsp10).1, (abs_le.mp hft10).1, (abs_le.mp hsp11).1, (abs_le.mp hft11).1]

private lemma shard_C_1_sp {j t : ℕ} (_hj1 : 2304 ≤ j) (_ht : t < 256) (_ht_eq : t = j - 2304) :
    ∀ i < 15, (laneInt 80 (zone_C_1_bs.getD i (0, 0)).1 (zone_C_1_bs.getD i (0, 0)).2 t : ℝ) = (if i < 9 then (laneInt 80 (sp_C_1_BpFn i) (sp_C_1_BmFn i) (j - 2048) : ℝ) else 0) + (if i < 10 then (laneInt 80 (sp_C_2_BpFn i) (sp_C_2_BmFn i) (j - 2048) : ℝ) else 0) + (if i < 12 then (laneInt 80 (sp_C_3_BpFn i) (sp_C_3_BmFn i) (j - 2048) : ℝ) else 0) + (if i < 13 then (laneInt 80 (sp_C_4_BpFn i) (sp_C_4_BmFn i) (j - 2048) : ℝ) else 0) + (if i < 15 then (laneInt 80 (sp_C_5_BpFn i) (sp_C_5_BmFn i) (j - 2048) : ℝ) else 0) + (if i < 15 then (laneInt 80 (sp_C_6_BpFn i) (sp_C_6_BmFn i) (j - 2048) : ℝ) else 0) := by
  intro i hi; match i with
  | 0 =>
    have hsl := sum_list_laneInt (W := 80) (B := 74) (by omega) [(sliceL 80 256 256 sp_C_1_Bp_0, sliceL 80 256 256 sp_C_1_Bm_0), (sliceL 80 256 256 sp_C_2_Bp_0, sliceL 80 256 256 sp_C_2_Bm_0), (sliceL 80 256 256 sp_C_3_Bp_0, sliceL 80 256 256 sp_C_3_Bm_0), (sliceL 80 256 256 sp_C_4_Bp_0, sliceL 80 256 256 sp_C_4_Bm_0), (sliceL 80 256 256 sp_C_5_Bp_0, sliceL 80 256 256 sp_C_5_Bm_0), (sliceL 80 256 256 sp_C_6_Bp_0, sliceL 80 256 256 sp_C_6_Bm_0)] (by norm_num) (fun pm hpm => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hpm
      rcases hpm with rfl | rfl | rfl | rfl | rfl | rfl
      · exact fun m => ⟨lane_sliceL_lt (fun k _ => (sp_C_1_B_bd 0 _).1) m, lane_sliceL_lt (fun k _ => (sp_C_1_B_bd 0 _).2) m⟩
      · exact fun m => ⟨lane_sliceL_lt (fun k _ => (sp_C_2_B_bd 0 _).1) m, lane_sliceL_lt (fun k _ => (sp_C_2_B_bd 0 _).2) m⟩
      · exact fun m => ⟨lane_sliceL_lt (fun k _ => (sp_C_3_B_bd 0 _).1) m, lane_sliceL_lt (fun k _ => (sp_C_3_B_bd 0 _).2) m⟩
      · exact fun m => ⟨lane_sliceL_lt (fun k _ => (sp_C_4_B_bd 0 _).1) m, lane_sliceL_lt (fun k _ => (sp_C_4_B_bd 0 _).2) m⟩
      · exact fun m => ⟨lane_sliceL_lt (fun k _ => (sp_C_5_B_bd 0 _).1) m, lane_sliceL_lt (fun k _ => (sp_C_5_B_bd 0 _).2) m⟩
      · exact fun m => ⟨lane_sliceL_lt (fun k _ => (sp_C_6_B_bd 0 _).1) m, lane_sliceL_lt (fun k _ => (sp_C_6_B_bd 0 _).2) m⟩) t
    have heq : (laneInt 80 (zone_C_1_bs.getD 0 (0, 0)).1 (zone_C_1_bs.getD 0 (0, 0)).2 t : ℝ) = (([(sliceL 80 256 256 sp_C_1_Bp_0, sliceL 80 256 256 sp_C_1_Bm_0), (sliceL 80 256 256 sp_C_2_Bp_0, sliceL 80 256 256 sp_C_2_Bm_0), (sliceL 80 256 256 sp_C_3_Bp_0, sliceL 80 256 256 sp_C_3_Bm_0), (sliceL 80 256 256 sp_C_4_Bp_0, sliceL 80 256 256 sp_C_4_Bm_0), (sliceL 80 256 256 sp_C_5_Bp_0, sliceL 80 256 256 sp_C_5_Bm_0), (sliceL 80 256 256 sp_C_6_Bp_0, sliceL 80 256 256 sp_C_6_Bm_0)].map fun pm => laneInt 80 pm.1 pm.2 t).sum : ℝ) := by change (laneInt 80 z_C_1_bp_0 z_C_1_bm_0 t : ℝ) = _; rw [z_C_1_bp_0_eq, z_C_1_bm_0_eq]; exact_mod_cast hsl
    rw [heq]; simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, Int.cast_add, laneInt_sliceL 80 256 256 _ _ t _ht, show 256 + t = j - 2048 by omega, sp_C_1_BpFn, sp_C_1_BmFn, sp_C_2_BpFn, sp_C_2_BmFn, sp_C_3_BpFn, sp_C_3_BmFn, sp_C_4_BpFn, sp_C_4_BmFn, sp_C_5_BpFn, sp_C_5_BmFn, sp_C_6_BpFn, sp_C_6_BmFn]; norm_num; ring
  | 1 =>
    have hsl := sum_list_laneInt (W := 80) (B := 74) (by omega) [(sliceL 80 256 256 sp_C_1_Bp_1, sliceL 80 256 256 sp_C_1_Bm_1), (sliceL 80 256 256 sp_C_2_Bp_1, sliceL 80 256 256 sp_C_2_Bm_1), (sliceL 80 256 256 sp_C_3_Bp_1, sliceL 80 256 256 sp_C_3_Bm_1), (sliceL 80 256 256 sp_C_4_Bp_1, sliceL 80 256 256 sp_C_4_Bm_1), (sliceL 80 256 256 sp_C_5_Bp_1, sliceL 80 256 256 sp_C_5_Bm_1), (sliceL 80 256 256 sp_C_6_Bp_1, sliceL 80 256 256 sp_C_6_Bm_1)] (by norm_num) (fun pm hpm => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hpm
      rcases hpm with rfl | rfl | rfl | rfl | rfl | rfl
      · exact fun m => ⟨lane_sliceL_lt (fun k _ => (sp_C_1_B_bd 1 _).1) m, lane_sliceL_lt (fun k _ => (sp_C_1_B_bd 1 _).2) m⟩
      · exact fun m => ⟨lane_sliceL_lt (fun k _ => (sp_C_2_B_bd 1 _).1) m, lane_sliceL_lt (fun k _ => (sp_C_2_B_bd 1 _).2) m⟩
      · exact fun m => ⟨lane_sliceL_lt (fun k _ => (sp_C_3_B_bd 1 _).1) m, lane_sliceL_lt (fun k _ => (sp_C_3_B_bd 1 _).2) m⟩
      · exact fun m => ⟨lane_sliceL_lt (fun k _ => (sp_C_4_B_bd 1 _).1) m, lane_sliceL_lt (fun k _ => (sp_C_4_B_bd 1 _).2) m⟩
      · exact fun m => ⟨lane_sliceL_lt (fun k _ => (sp_C_5_B_bd 1 _).1) m, lane_sliceL_lt (fun k _ => (sp_C_5_B_bd 1 _).2) m⟩
      · exact fun m => ⟨lane_sliceL_lt (fun k _ => (sp_C_6_B_bd 1 _).1) m, lane_sliceL_lt (fun k _ => (sp_C_6_B_bd 1 _).2) m⟩) t
    have heq : (laneInt 80 (zone_C_1_bs.getD 1 (0, 0)).1 (zone_C_1_bs.getD 1 (0, 0)).2 t : ℝ) = (([(sliceL 80 256 256 sp_C_1_Bp_1, sliceL 80 256 256 sp_C_1_Bm_1), (sliceL 80 256 256 sp_C_2_Bp_1, sliceL 80 256 256 sp_C_2_Bm_1), (sliceL 80 256 256 sp_C_3_Bp_1, sliceL 80 256 256 sp_C_3_Bm_1), (sliceL 80 256 256 sp_C_4_Bp_1, sliceL 80 256 256 sp_C_4_Bm_1), (sliceL 80 256 256 sp_C_5_Bp_1, sliceL 80 256 256 sp_C_5_Bm_1), (sliceL 80 256 256 sp_C_6_Bp_1, sliceL 80 256 256 sp_C_6_Bm_1)].map fun pm => laneInt 80 pm.1 pm.2 t).sum : ℝ) := by change (laneInt 80 z_C_1_bp_1 z_C_1_bm_1 t : ℝ) = _; rw [z_C_1_bp_1_eq, z_C_1_bm_1_eq]; exact_mod_cast hsl
    rw [heq]; simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, Int.cast_add, laneInt_sliceL 80 256 256 _ _ t _ht, show 256 + t = j - 2048 by omega, sp_C_1_BpFn, sp_C_1_BmFn, sp_C_2_BpFn, sp_C_2_BmFn, sp_C_3_BpFn, sp_C_3_BmFn, sp_C_4_BpFn, sp_C_4_BmFn, sp_C_5_BpFn, sp_C_5_BmFn, sp_C_6_BpFn, sp_C_6_BmFn]; norm_num; ring
  | 2 =>
    have hsl := sum_list_laneInt (W := 80) (B := 74) (by omega) [(sliceL 80 256 256 sp_C_1_Bp_2, sliceL 80 256 256 sp_C_1_Bm_2), (sliceL 80 256 256 sp_C_2_Bp_2, sliceL 80 256 256 sp_C_2_Bm_2), (sliceL 80 256 256 sp_C_3_Bp_2, sliceL 80 256 256 sp_C_3_Bm_2), (sliceL 80 256 256 sp_C_4_Bp_2, sliceL 80 256 256 sp_C_4_Bm_2), (sliceL 80 256 256 sp_C_5_Bp_2, sliceL 80 256 256 sp_C_5_Bm_2), (sliceL 80 256 256 sp_C_6_Bp_2, sliceL 80 256 256 sp_C_6_Bm_2)] (by norm_num) (fun pm hpm => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hpm
      rcases hpm with rfl | rfl | rfl | rfl | rfl | rfl
      · exact fun m => ⟨lane_sliceL_lt (fun k _ => (sp_C_1_B_bd 2 _).1) m, lane_sliceL_lt (fun k _ => (sp_C_1_B_bd 2 _).2) m⟩
      · exact fun m => ⟨lane_sliceL_lt (fun k _ => (sp_C_2_B_bd 2 _).1) m, lane_sliceL_lt (fun k _ => (sp_C_2_B_bd 2 _).2) m⟩
      · exact fun m => ⟨lane_sliceL_lt (fun k _ => (sp_C_3_B_bd 2 _).1) m, lane_sliceL_lt (fun k _ => (sp_C_3_B_bd 2 _).2) m⟩
      · exact fun m => ⟨lane_sliceL_lt (fun k _ => (sp_C_4_B_bd 2 _).1) m, lane_sliceL_lt (fun k _ => (sp_C_4_B_bd 2 _).2) m⟩
      · exact fun m => ⟨lane_sliceL_lt (fun k _ => (sp_C_5_B_bd 2 _).1) m, lane_sliceL_lt (fun k _ => (sp_C_5_B_bd 2 _).2) m⟩
      · exact fun m => ⟨lane_sliceL_lt (fun k _ => (sp_C_6_B_bd 2 _).1) m, lane_sliceL_lt (fun k _ => (sp_C_6_B_bd 2 _).2) m⟩) t
    have heq : (laneInt 80 (zone_C_1_bs.getD 2 (0, 0)).1 (zone_C_1_bs.getD 2 (0, 0)).2 t : ℝ) = (([(sliceL 80 256 256 sp_C_1_Bp_2, sliceL 80 256 256 sp_C_1_Bm_2), (sliceL 80 256 256 sp_C_2_Bp_2, sliceL 80 256 256 sp_C_2_Bm_2), (sliceL 80 256 256 sp_C_3_Bp_2, sliceL 80 256 256 sp_C_3_Bm_2), (sliceL 80 256 256 sp_C_4_Bp_2, sliceL 80 256 256 sp_C_4_Bm_2), (sliceL 80 256 256 sp_C_5_Bp_2, sliceL 80 256 256 sp_C_5_Bm_2), (sliceL 80 256 256 sp_C_6_Bp_2, sliceL 80 256 256 sp_C_6_Bm_2)].map fun pm => laneInt 80 pm.1 pm.2 t).sum : ℝ) := by change (laneInt 80 z_C_1_bp_2 z_C_1_bm_2 t : ℝ) = _; rw [z_C_1_bp_2_eq, z_C_1_bm_2_eq]; exact_mod_cast hsl
    rw [heq]; simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, Int.cast_add, laneInt_sliceL 80 256 256 _ _ t _ht, show 256 + t = j - 2048 by omega, sp_C_1_BpFn, sp_C_1_BmFn, sp_C_2_BpFn, sp_C_2_BmFn, sp_C_3_BpFn, sp_C_3_BmFn, sp_C_4_BpFn, sp_C_4_BmFn, sp_C_5_BpFn, sp_C_5_BmFn, sp_C_6_BpFn, sp_C_6_BmFn]; norm_num; ring
  | 3 =>
    have hsl := sum_list_laneInt (W := 80) (B := 74) (by omega) [(sliceL 80 256 256 sp_C_1_Bp_3, sliceL 80 256 256 sp_C_1_Bm_3), (sliceL 80 256 256 sp_C_2_Bp_3, sliceL 80 256 256 sp_C_2_Bm_3), (sliceL 80 256 256 sp_C_3_Bp_3, sliceL 80 256 256 sp_C_3_Bm_3), (sliceL 80 256 256 sp_C_4_Bp_3, sliceL 80 256 256 sp_C_4_Bm_3), (sliceL 80 256 256 sp_C_5_Bp_3, sliceL 80 256 256 sp_C_5_Bm_3), (sliceL 80 256 256 sp_C_6_Bp_3, sliceL 80 256 256 sp_C_6_Bm_3)] (by norm_num) (fun pm hpm => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hpm
      rcases hpm with rfl | rfl | rfl | rfl | rfl | rfl
      · exact fun m => ⟨lane_sliceL_lt (fun k _ => (sp_C_1_B_bd 3 _).1) m, lane_sliceL_lt (fun k _ => (sp_C_1_B_bd 3 _).2) m⟩
      · exact fun m => ⟨lane_sliceL_lt (fun k _ => (sp_C_2_B_bd 3 _).1) m, lane_sliceL_lt (fun k _ => (sp_C_2_B_bd 3 _).2) m⟩
      · exact fun m => ⟨lane_sliceL_lt (fun k _ => (sp_C_3_B_bd 3 _).1) m, lane_sliceL_lt (fun k _ => (sp_C_3_B_bd 3 _).2) m⟩
      · exact fun m => ⟨lane_sliceL_lt (fun k _ => (sp_C_4_B_bd 3 _).1) m, lane_sliceL_lt (fun k _ => (sp_C_4_B_bd 3 _).2) m⟩
      · exact fun m => ⟨lane_sliceL_lt (fun k _ => (sp_C_5_B_bd 3 _).1) m, lane_sliceL_lt (fun k _ => (sp_C_5_B_bd 3 _).2) m⟩
      · exact fun m => ⟨lane_sliceL_lt (fun k _ => (sp_C_6_B_bd 3 _).1) m, lane_sliceL_lt (fun k _ => (sp_C_6_B_bd 3 _).2) m⟩) t
    have heq : (laneInt 80 (zone_C_1_bs.getD 3 (0, 0)).1 (zone_C_1_bs.getD 3 (0, 0)).2 t : ℝ) = (([(sliceL 80 256 256 sp_C_1_Bp_3, sliceL 80 256 256 sp_C_1_Bm_3), (sliceL 80 256 256 sp_C_2_Bp_3, sliceL 80 256 256 sp_C_2_Bm_3), (sliceL 80 256 256 sp_C_3_Bp_3, sliceL 80 256 256 sp_C_3_Bm_3), (sliceL 80 256 256 sp_C_4_Bp_3, sliceL 80 256 256 sp_C_4_Bm_3), (sliceL 80 256 256 sp_C_5_Bp_3, sliceL 80 256 256 sp_C_5_Bm_3), (sliceL 80 256 256 sp_C_6_Bp_3, sliceL 80 256 256 sp_C_6_Bm_3)].map fun pm => laneInt 80 pm.1 pm.2 t).sum : ℝ) := by change (laneInt 80 z_C_1_bp_3 z_C_1_bm_3 t : ℝ) = _; rw [z_C_1_bp_3_eq, z_C_1_bm_3_eq]; exact_mod_cast hsl
    rw [heq]; simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, Int.cast_add, laneInt_sliceL 80 256 256 _ _ t _ht, show 256 + t = j - 2048 by omega, sp_C_1_BpFn, sp_C_1_BmFn, sp_C_2_BpFn, sp_C_2_BmFn, sp_C_3_BpFn, sp_C_3_BmFn, sp_C_4_BpFn, sp_C_4_BmFn, sp_C_5_BpFn, sp_C_5_BmFn, sp_C_6_BpFn, sp_C_6_BmFn]; norm_num; ring
  | 4 =>
    have hsl := sum_list_laneInt (W := 80) (B := 74) (by omega) [(sliceL 80 256 256 sp_C_1_Bp_4, sliceL 80 256 256 sp_C_1_Bm_4), (sliceL 80 256 256 sp_C_2_Bp_4, sliceL 80 256 256 sp_C_2_Bm_4), (sliceL 80 256 256 sp_C_3_Bp_4, sliceL 80 256 256 sp_C_3_Bm_4), (sliceL 80 256 256 sp_C_4_Bp_4, sliceL 80 256 256 sp_C_4_Bm_4), (sliceL 80 256 256 sp_C_5_Bp_4, sliceL 80 256 256 sp_C_5_Bm_4), (sliceL 80 256 256 sp_C_6_Bp_4, sliceL 80 256 256 sp_C_6_Bm_4)] (by norm_num) (fun pm hpm => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hpm
      rcases hpm with rfl | rfl | rfl | rfl | rfl | rfl
      · exact fun m => ⟨lane_sliceL_lt (fun k _ => (sp_C_1_B_bd 4 _).1) m, lane_sliceL_lt (fun k _ => (sp_C_1_B_bd 4 _).2) m⟩
      · exact fun m => ⟨lane_sliceL_lt (fun k _ => (sp_C_2_B_bd 4 _).1) m, lane_sliceL_lt (fun k _ => (sp_C_2_B_bd 4 _).2) m⟩
      · exact fun m => ⟨lane_sliceL_lt (fun k _ => (sp_C_3_B_bd 4 _).1) m, lane_sliceL_lt (fun k _ => (sp_C_3_B_bd 4 _).2) m⟩
      · exact fun m => ⟨lane_sliceL_lt (fun k _ => (sp_C_4_B_bd 4 _).1) m, lane_sliceL_lt (fun k _ => (sp_C_4_B_bd 4 _).2) m⟩
      · exact fun m => ⟨lane_sliceL_lt (fun k _ => (sp_C_5_B_bd 4 _).1) m, lane_sliceL_lt (fun k _ => (sp_C_5_B_bd 4 _).2) m⟩
      · exact fun m => ⟨lane_sliceL_lt (fun k _ => (sp_C_6_B_bd 4 _).1) m, lane_sliceL_lt (fun k _ => (sp_C_6_B_bd 4 _).2) m⟩) t
    have heq : (laneInt 80 (zone_C_1_bs.getD 4 (0, 0)).1 (zone_C_1_bs.getD 4 (0, 0)).2 t : ℝ) = (([(sliceL 80 256 256 sp_C_1_Bp_4, sliceL 80 256 256 sp_C_1_Bm_4), (sliceL 80 256 256 sp_C_2_Bp_4, sliceL 80 256 256 sp_C_2_Bm_4), (sliceL 80 256 256 sp_C_3_Bp_4, sliceL 80 256 256 sp_C_3_Bm_4), (sliceL 80 256 256 sp_C_4_Bp_4, sliceL 80 256 256 sp_C_4_Bm_4), (sliceL 80 256 256 sp_C_5_Bp_4, sliceL 80 256 256 sp_C_5_Bm_4), (sliceL 80 256 256 sp_C_6_Bp_4, sliceL 80 256 256 sp_C_6_Bm_4)].map fun pm => laneInt 80 pm.1 pm.2 t).sum : ℝ) := by change (laneInt 80 z_C_1_bp_4 z_C_1_bm_4 t : ℝ) = _; rw [z_C_1_bp_4_eq, z_C_1_bm_4_eq]; exact_mod_cast hsl
    rw [heq]; simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, Int.cast_add, laneInt_sliceL 80 256 256 _ _ t _ht, show 256 + t = j - 2048 by omega, sp_C_1_BpFn, sp_C_1_BmFn, sp_C_2_BpFn, sp_C_2_BmFn, sp_C_3_BpFn, sp_C_3_BmFn, sp_C_4_BpFn, sp_C_4_BmFn, sp_C_5_BpFn, sp_C_5_BmFn, sp_C_6_BpFn, sp_C_6_BmFn]; norm_num; ring
  | 5 =>
    have hsl := sum_list_laneInt (W := 80) (B := 74) (by omega) [(sliceL 80 256 256 sp_C_1_Bp_5, sliceL 80 256 256 sp_C_1_Bm_5), (sliceL 80 256 256 sp_C_2_Bp_5, sliceL 80 256 256 sp_C_2_Bm_5), (sliceL 80 256 256 sp_C_3_Bp_5, sliceL 80 256 256 sp_C_3_Bm_5), (sliceL 80 256 256 sp_C_4_Bp_5, sliceL 80 256 256 sp_C_4_Bm_5), (sliceL 80 256 256 sp_C_5_Bp_5, sliceL 80 256 256 sp_C_5_Bm_5), (sliceL 80 256 256 sp_C_6_Bp_5, sliceL 80 256 256 sp_C_6_Bm_5)] (by norm_num) (fun pm hpm => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hpm
      rcases hpm with rfl | rfl | rfl | rfl | rfl | rfl
      · exact fun m => ⟨lane_sliceL_lt (fun k _ => (sp_C_1_B_bd 5 _).1) m, lane_sliceL_lt (fun k _ => (sp_C_1_B_bd 5 _).2) m⟩
      · exact fun m => ⟨lane_sliceL_lt (fun k _ => (sp_C_2_B_bd 5 _).1) m, lane_sliceL_lt (fun k _ => (sp_C_2_B_bd 5 _).2) m⟩
      · exact fun m => ⟨lane_sliceL_lt (fun k _ => (sp_C_3_B_bd 5 _).1) m, lane_sliceL_lt (fun k _ => (sp_C_3_B_bd 5 _).2) m⟩
      · exact fun m => ⟨lane_sliceL_lt (fun k _ => (sp_C_4_B_bd 5 _).1) m, lane_sliceL_lt (fun k _ => (sp_C_4_B_bd 5 _).2) m⟩
      · exact fun m => ⟨lane_sliceL_lt (fun k _ => (sp_C_5_B_bd 5 _).1) m, lane_sliceL_lt (fun k _ => (sp_C_5_B_bd 5 _).2) m⟩
      · exact fun m => ⟨lane_sliceL_lt (fun k _ => (sp_C_6_B_bd 5 _).1) m, lane_sliceL_lt (fun k _ => (sp_C_6_B_bd 5 _).2) m⟩) t
    have heq : (laneInt 80 (zone_C_1_bs.getD 5 (0, 0)).1 (zone_C_1_bs.getD 5 (0, 0)).2 t : ℝ) = (([(sliceL 80 256 256 sp_C_1_Bp_5, sliceL 80 256 256 sp_C_1_Bm_5), (sliceL 80 256 256 sp_C_2_Bp_5, sliceL 80 256 256 sp_C_2_Bm_5), (sliceL 80 256 256 sp_C_3_Bp_5, sliceL 80 256 256 sp_C_3_Bm_5), (sliceL 80 256 256 sp_C_4_Bp_5, sliceL 80 256 256 sp_C_4_Bm_5), (sliceL 80 256 256 sp_C_5_Bp_5, sliceL 80 256 256 sp_C_5_Bm_5), (sliceL 80 256 256 sp_C_6_Bp_5, sliceL 80 256 256 sp_C_6_Bm_5)].map fun pm => laneInt 80 pm.1 pm.2 t).sum : ℝ) := by change (laneInt 80 z_C_1_bp_5 z_C_1_bm_5 t : ℝ) = _; rw [z_C_1_bp_5_eq, z_C_1_bm_5_eq]; exact_mod_cast hsl
    rw [heq]; simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, Int.cast_add, laneInt_sliceL 80 256 256 _ _ t _ht, show 256 + t = j - 2048 by omega, sp_C_1_BpFn, sp_C_1_BmFn, sp_C_2_BpFn, sp_C_2_BmFn, sp_C_3_BpFn, sp_C_3_BmFn, sp_C_4_BpFn, sp_C_4_BmFn, sp_C_5_BpFn, sp_C_5_BmFn, sp_C_6_BpFn, sp_C_6_BmFn]; norm_num; ring
  | 6 =>
    have hsl := sum_list_laneInt (W := 80) (B := 74) (by omega) [(sliceL 80 256 256 sp_C_1_Bp_6, sliceL 80 256 256 sp_C_1_Bm_6), (sliceL 80 256 256 sp_C_2_Bp_6, sliceL 80 256 256 sp_C_2_Bm_6), (sliceL 80 256 256 sp_C_3_Bp_6, sliceL 80 256 256 sp_C_3_Bm_6), (sliceL 80 256 256 sp_C_4_Bp_6, sliceL 80 256 256 sp_C_4_Bm_6), (sliceL 80 256 256 sp_C_5_Bp_6, sliceL 80 256 256 sp_C_5_Bm_6), (sliceL 80 256 256 sp_C_6_Bp_6, sliceL 80 256 256 sp_C_6_Bm_6)] (by norm_num) (fun pm hpm => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hpm
      rcases hpm with rfl | rfl | rfl | rfl | rfl | rfl
      · exact fun m => ⟨lane_sliceL_lt (fun k _ => (sp_C_1_B_bd 6 _).1) m, lane_sliceL_lt (fun k _ => (sp_C_1_B_bd 6 _).2) m⟩
      · exact fun m => ⟨lane_sliceL_lt (fun k _ => (sp_C_2_B_bd 6 _).1) m, lane_sliceL_lt (fun k _ => (sp_C_2_B_bd 6 _).2) m⟩
      · exact fun m => ⟨lane_sliceL_lt (fun k _ => (sp_C_3_B_bd 6 _).1) m, lane_sliceL_lt (fun k _ => (sp_C_3_B_bd 6 _).2) m⟩
      · exact fun m => ⟨lane_sliceL_lt (fun k _ => (sp_C_4_B_bd 6 _).1) m, lane_sliceL_lt (fun k _ => (sp_C_4_B_bd 6 _).2) m⟩
      · exact fun m => ⟨lane_sliceL_lt (fun k _ => (sp_C_5_B_bd 6 _).1) m, lane_sliceL_lt (fun k _ => (sp_C_5_B_bd 6 _).2) m⟩
      · exact fun m => ⟨lane_sliceL_lt (fun k _ => (sp_C_6_B_bd 6 _).1) m, lane_sliceL_lt (fun k _ => (sp_C_6_B_bd 6 _).2) m⟩) t
    have heq : (laneInt 80 (zone_C_1_bs.getD 6 (0, 0)).1 (zone_C_1_bs.getD 6 (0, 0)).2 t : ℝ) = (([(sliceL 80 256 256 sp_C_1_Bp_6, sliceL 80 256 256 sp_C_1_Bm_6), (sliceL 80 256 256 sp_C_2_Bp_6, sliceL 80 256 256 sp_C_2_Bm_6), (sliceL 80 256 256 sp_C_3_Bp_6, sliceL 80 256 256 sp_C_3_Bm_6), (sliceL 80 256 256 sp_C_4_Bp_6, sliceL 80 256 256 sp_C_4_Bm_6), (sliceL 80 256 256 sp_C_5_Bp_6, sliceL 80 256 256 sp_C_5_Bm_6), (sliceL 80 256 256 sp_C_6_Bp_6, sliceL 80 256 256 sp_C_6_Bm_6)].map fun pm => laneInt 80 pm.1 pm.2 t).sum : ℝ) := by change (laneInt 80 z_C_1_bp_6 z_C_1_bm_6 t : ℝ) = _; rw [z_C_1_bp_6_eq, z_C_1_bm_6_eq]; exact_mod_cast hsl
    rw [heq]; simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, Int.cast_add, laneInt_sliceL 80 256 256 _ _ t _ht, show 256 + t = j - 2048 by omega, sp_C_1_BpFn, sp_C_1_BmFn, sp_C_2_BpFn, sp_C_2_BmFn, sp_C_3_BpFn, sp_C_3_BmFn, sp_C_4_BpFn, sp_C_4_BmFn, sp_C_5_BpFn, sp_C_5_BmFn, sp_C_6_BpFn, sp_C_6_BmFn]; norm_num; ring
  | 7 =>
    have hsl := sum_list_laneInt (W := 80) (B := 74) (by omega) [(sliceL 80 256 256 sp_C_1_Bp_7, sliceL 80 256 256 sp_C_1_Bm_7), (sliceL 80 256 256 sp_C_2_Bp_7, sliceL 80 256 256 sp_C_2_Bm_7), (sliceL 80 256 256 sp_C_3_Bp_7, sliceL 80 256 256 sp_C_3_Bm_7), (sliceL 80 256 256 sp_C_4_Bp_7, sliceL 80 256 256 sp_C_4_Bm_7), (sliceL 80 256 256 sp_C_5_Bp_7, sliceL 80 256 256 sp_C_5_Bm_7), (sliceL 80 256 256 sp_C_6_Bp_7, sliceL 80 256 256 sp_C_6_Bm_7)] (by norm_num) (fun pm hpm => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hpm
      rcases hpm with rfl | rfl | rfl | rfl | rfl | rfl
      · exact fun m => ⟨lane_sliceL_lt (fun k _ => (sp_C_1_B_bd 7 _).1) m, lane_sliceL_lt (fun k _ => (sp_C_1_B_bd 7 _).2) m⟩
      · exact fun m => ⟨lane_sliceL_lt (fun k _ => (sp_C_2_B_bd 7 _).1) m, lane_sliceL_lt (fun k _ => (sp_C_2_B_bd 7 _).2) m⟩
      · exact fun m => ⟨lane_sliceL_lt (fun k _ => (sp_C_3_B_bd 7 _).1) m, lane_sliceL_lt (fun k _ => (sp_C_3_B_bd 7 _).2) m⟩
      · exact fun m => ⟨lane_sliceL_lt (fun k _ => (sp_C_4_B_bd 7 _).1) m, lane_sliceL_lt (fun k _ => (sp_C_4_B_bd 7 _).2) m⟩
      · exact fun m => ⟨lane_sliceL_lt (fun k _ => (sp_C_5_B_bd 7 _).1) m, lane_sliceL_lt (fun k _ => (sp_C_5_B_bd 7 _).2) m⟩
      · exact fun m => ⟨lane_sliceL_lt (fun k _ => (sp_C_6_B_bd 7 _).1) m, lane_sliceL_lt (fun k _ => (sp_C_6_B_bd 7 _).2) m⟩) t
    have heq : (laneInt 80 (zone_C_1_bs.getD 7 (0, 0)).1 (zone_C_1_bs.getD 7 (0, 0)).2 t : ℝ) = (([(sliceL 80 256 256 sp_C_1_Bp_7, sliceL 80 256 256 sp_C_1_Bm_7), (sliceL 80 256 256 sp_C_2_Bp_7, sliceL 80 256 256 sp_C_2_Bm_7), (sliceL 80 256 256 sp_C_3_Bp_7, sliceL 80 256 256 sp_C_3_Bm_7), (sliceL 80 256 256 sp_C_4_Bp_7, sliceL 80 256 256 sp_C_4_Bm_7), (sliceL 80 256 256 sp_C_5_Bp_7, sliceL 80 256 256 sp_C_5_Bm_7), (sliceL 80 256 256 sp_C_6_Bp_7, sliceL 80 256 256 sp_C_6_Bm_7)].map fun pm => laneInt 80 pm.1 pm.2 t).sum : ℝ) := by change (laneInt 80 z_C_1_bp_7 z_C_1_bm_7 t : ℝ) = _; rw [z_C_1_bp_7_eq, z_C_1_bm_7_eq]; exact_mod_cast hsl
    rw [heq]; simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, Int.cast_add, laneInt_sliceL 80 256 256 _ _ t _ht, show 256 + t = j - 2048 by omega, sp_C_1_BpFn, sp_C_1_BmFn, sp_C_2_BpFn, sp_C_2_BmFn, sp_C_3_BpFn, sp_C_3_BmFn, sp_C_4_BpFn, sp_C_4_BmFn, sp_C_5_BpFn, sp_C_5_BmFn, sp_C_6_BpFn, sp_C_6_BmFn]; norm_num; ring
  | 8 =>
    have hsl := sum_list_laneInt (W := 80) (B := 74) (by omega) [(sliceL 80 256 256 sp_C_1_Bp_8, sliceL 80 256 256 sp_C_1_Bm_8), (sliceL 80 256 256 sp_C_2_Bp_8, sliceL 80 256 256 sp_C_2_Bm_8), (sliceL 80 256 256 sp_C_3_Bp_8, sliceL 80 256 256 sp_C_3_Bm_8), (sliceL 80 256 256 sp_C_4_Bp_8, sliceL 80 256 256 sp_C_4_Bm_8), (sliceL 80 256 256 sp_C_5_Bp_8, sliceL 80 256 256 sp_C_5_Bm_8), (sliceL 80 256 256 sp_C_6_Bp_8, sliceL 80 256 256 sp_C_6_Bm_8)] (by norm_num) (fun pm hpm => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hpm
      rcases hpm with rfl | rfl | rfl | rfl | rfl | rfl
      · exact fun m => ⟨lane_sliceL_lt (fun k _ => (sp_C_1_B_bd 8 _).1) m, lane_sliceL_lt (fun k _ => (sp_C_1_B_bd 8 _).2) m⟩
      · exact fun m => ⟨lane_sliceL_lt (fun k _ => (sp_C_2_B_bd 8 _).1) m, lane_sliceL_lt (fun k _ => (sp_C_2_B_bd 8 _).2) m⟩
      · exact fun m => ⟨lane_sliceL_lt (fun k _ => (sp_C_3_B_bd 8 _).1) m, lane_sliceL_lt (fun k _ => (sp_C_3_B_bd 8 _).2) m⟩
      · exact fun m => ⟨lane_sliceL_lt (fun k _ => (sp_C_4_B_bd 8 _).1) m, lane_sliceL_lt (fun k _ => (sp_C_4_B_bd 8 _).2) m⟩
      · exact fun m => ⟨lane_sliceL_lt (fun k _ => (sp_C_5_B_bd 8 _).1) m, lane_sliceL_lt (fun k _ => (sp_C_5_B_bd 8 _).2) m⟩
      · exact fun m => ⟨lane_sliceL_lt (fun k _ => (sp_C_6_B_bd 8 _).1) m, lane_sliceL_lt (fun k _ => (sp_C_6_B_bd 8 _).2) m⟩) t
    have heq : (laneInt 80 (zone_C_1_bs.getD 8 (0, 0)).1 (zone_C_1_bs.getD 8 (0, 0)).2 t : ℝ) = (([(sliceL 80 256 256 sp_C_1_Bp_8, sliceL 80 256 256 sp_C_1_Bm_8), (sliceL 80 256 256 sp_C_2_Bp_8, sliceL 80 256 256 sp_C_2_Bm_8), (sliceL 80 256 256 sp_C_3_Bp_8, sliceL 80 256 256 sp_C_3_Bm_8), (sliceL 80 256 256 sp_C_4_Bp_8, sliceL 80 256 256 sp_C_4_Bm_8), (sliceL 80 256 256 sp_C_5_Bp_8, sliceL 80 256 256 sp_C_5_Bm_8), (sliceL 80 256 256 sp_C_6_Bp_8, sliceL 80 256 256 sp_C_6_Bm_8)].map fun pm => laneInt 80 pm.1 pm.2 t).sum : ℝ) := by change (laneInt 80 z_C_1_bp_8 z_C_1_bm_8 t : ℝ) = _; rw [z_C_1_bp_8_eq, z_C_1_bm_8_eq]; exact_mod_cast hsl
    rw [heq]; simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, Int.cast_add, laneInt_sliceL 80 256 256 _ _ t _ht, show 256 + t = j - 2048 by omega, sp_C_1_BpFn, sp_C_1_BmFn, sp_C_2_BpFn, sp_C_2_BmFn, sp_C_3_BpFn, sp_C_3_BmFn, sp_C_4_BpFn, sp_C_4_BmFn, sp_C_5_BpFn, sp_C_5_BmFn, sp_C_6_BpFn, sp_C_6_BmFn]; norm_num; ring
  | 9 =>
    have hsl := sum_list_laneInt (W := 80) (B := 74) (by omega) [(sliceL 80 256 256 sp_C_2_Bp_9, sliceL 80 256 256 sp_C_2_Bm_9), (sliceL 80 256 256 sp_C_3_Bp_9, sliceL 80 256 256 sp_C_3_Bm_9), (sliceL 80 256 256 sp_C_4_Bp_9, sliceL 80 256 256 sp_C_4_Bm_9), (sliceL 80 256 256 sp_C_5_Bp_9, sliceL 80 256 256 sp_C_5_Bm_9), (sliceL 80 256 256 sp_C_6_Bp_9, sliceL 80 256 256 sp_C_6_Bm_9)] (by norm_num) (fun pm hpm => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hpm
      rcases hpm with rfl | rfl | rfl | rfl | rfl
      · exact fun m => ⟨lane_sliceL_lt (fun k _ => (sp_C_2_B_bd 9 _).1) m, lane_sliceL_lt (fun k _ => (sp_C_2_B_bd 9 _).2) m⟩
      · exact fun m => ⟨lane_sliceL_lt (fun k _ => (sp_C_3_B_bd 9 _).1) m, lane_sliceL_lt (fun k _ => (sp_C_3_B_bd 9 _).2) m⟩
      · exact fun m => ⟨lane_sliceL_lt (fun k _ => (sp_C_4_B_bd 9 _).1) m, lane_sliceL_lt (fun k _ => (sp_C_4_B_bd 9 _).2) m⟩
      · exact fun m => ⟨lane_sliceL_lt (fun k _ => (sp_C_5_B_bd 9 _).1) m, lane_sliceL_lt (fun k _ => (sp_C_5_B_bd 9 _).2) m⟩
      · exact fun m => ⟨lane_sliceL_lt (fun k _ => (sp_C_6_B_bd 9 _).1) m, lane_sliceL_lt (fun k _ => (sp_C_6_B_bd 9 _).2) m⟩) t
    have heq : (laneInt 80 (zone_C_1_bs.getD 9 (0, 0)).1 (zone_C_1_bs.getD 9 (0, 0)).2 t : ℝ) = (([(sliceL 80 256 256 sp_C_2_Bp_9, sliceL 80 256 256 sp_C_2_Bm_9), (sliceL 80 256 256 sp_C_3_Bp_9, sliceL 80 256 256 sp_C_3_Bm_9), (sliceL 80 256 256 sp_C_4_Bp_9, sliceL 80 256 256 sp_C_4_Bm_9), (sliceL 80 256 256 sp_C_5_Bp_9, sliceL 80 256 256 sp_C_5_Bm_9), (sliceL 80 256 256 sp_C_6_Bp_9, sliceL 80 256 256 sp_C_6_Bm_9)].map fun pm => laneInt 80 pm.1 pm.2 t).sum : ℝ) := by change (laneInt 80 z_C_1_bp_9 z_C_1_bm_9 t : ℝ) = _; rw [z_C_1_bp_9_eq, z_C_1_bm_9_eq]; exact_mod_cast hsl
    rw [heq]; simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, Int.cast_add, laneInt_sliceL 80 256 256 _ _ t _ht, show 256 + t = j - 2048 by omega, sp_C_2_BpFn, sp_C_2_BmFn, sp_C_3_BpFn, sp_C_3_BmFn, sp_C_4_BpFn, sp_C_4_BmFn, sp_C_5_BpFn, sp_C_5_BmFn, sp_C_6_BpFn, sp_C_6_BmFn]; norm_num; ring
  | 10 =>
    have hsl := sum_list_laneInt (W := 80) (B := 74) (by omega) [(sliceL 80 256 256 sp_C_3_Bp_10, sliceL 80 256 256 sp_C_3_Bm_10), (sliceL 80 256 256 sp_C_4_Bp_10, sliceL 80 256 256 sp_C_4_Bm_10), (sliceL 80 256 256 sp_C_5_Bp_10, sliceL 80 256 256 sp_C_5_Bm_10), (sliceL 80 256 256 sp_C_6_Bp_10, sliceL 80 256 256 sp_C_6_Bm_10)] (by norm_num) (fun pm hpm => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hpm
      rcases hpm with rfl | rfl | rfl | rfl
      · exact fun m => ⟨lane_sliceL_lt (fun k _ => (sp_C_3_B_bd 10 _).1) m, lane_sliceL_lt (fun k _ => (sp_C_3_B_bd 10 _).2) m⟩
      · exact fun m => ⟨lane_sliceL_lt (fun k _ => (sp_C_4_B_bd 10 _).1) m, lane_sliceL_lt (fun k _ => (sp_C_4_B_bd 10 _).2) m⟩
      · exact fun m => ⟨lane_sliceL_lt (fun k _ => (sp_C_5_B_bd 10 _).1) m, lane_sliceL_lt (fun k _ => (sp_C_5_B_bd 10 _).2) m⟩
      · exact fun m => ⟨lane_sliceL_lt (fun k _ => (sp_C_6_B_bd 10 _).1) m, lane_sliceL_lt (fun k _ => (sp_C_6_B_bd 10 _).2) m⟩) t
    have heq : (laneInt 80 (zone_C_1_bs.getD 10 (0, 0)).1 (zone_C_1_bs.getD 10 (0, 0)).2 t : ℝ) = (([(sliceL 80 256 256 sp_C_3_Bp_10, sliceL 80 256 256 sp_C_3_Bm_10), (sliceL 80 256 256 sp_C_4_Bp_10, sliceL 80 256 256 sp_C_4_Bm_10), (sliceL 80 256 256 sp_C_5_Bp_10, sliceL 80 256 256 sp_C_5_Bm_10), (sliceL 80 256 256 sp_C_6_Bp_10, sliceL 80 256 256 sp_C_6_Bm_10)].map fun pm => laneInt 80 pm.1 pm.2 t).sum : ℝ) := by change (laneInt 80 z_C_1_bp_10 z_C_1_bm_10 t : ℝ) = _; rw [z_C_1_bp_10_eq, z_C_1_bm_10_eq]; exact_mod_cast hsl
    rw [heq]; simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, Int.cast_add, laneInt_sliceL 80 256 256 _ _ t _ht, show 256 + t = j - 2048 by omega, sp_C_3_BpFn, sp_C_3_BmFn, sp_C_4_BpFn, sp_C_4_BmFn, sp_C_5_BpFn, sp_C_5_BmFn, sp_C_6_BpFn, sp_C_6_BmFn]; norm_num; ring
  | 11 =>
    have hsl := sum_list_laneInt (W := 80) (B := 74) (by omega) [(sliceL 80 256 256 sp_C_3_Bp_11, sliceL 80 256 256 sp_C_3_Bm_11), (sliceL 80 256 256 sp_C_4_Bp_11, sliceL 80 256 256 sp_C_4_Bm_11), (sliceL 80 256 256 sp_C_5_Bp_11, sliceL 80 256 256 sp_C_5_Bm_11), (sliceL 80 256 256 sp_C_6_Bp_11, sliceL 80 256 256 sp_C_6_Bm_11)] (by norm_num) (fun pm hpm => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hpm
      rcases hpm with rfl | rfl | rfl | rfl
      · exact fun m => ⟨lane_sliceL_lt (fun k _ => (sp_C_3_B_bd 11 _).1) m, lane_sliceL_lt (fun k _ => (sp_C_3_B_bd 11 _).2) m⟩
      · exact fun m => ⟨lane_sliceL_lt (fun k _ => (sp_C_4_B_bd 11 _).1) m, lane_sliceL_lt (fun k _ => (sp_C_4_B_bd 11 _).2) m⟩
      · exact fun m => ⟨lane_sliceL_lt (fun k _ => (sp_C_5_B_bd 11 _).1) m, lane_sliceL_lt (fun k _ => (sp_C_5_B_bd 11 _).2) m⟩
      · exact fun m => ⟨lane_sliceL_lt (fun k _ => (sp_C_6_B_bd 11 _).1) m, lane_sliceL_lt (fun k _ => (sp_C_6_B_bd 11 _).2) m⟩) t
    have heq : (laneInt 80 (zone_C_1_bs.getD 11 (0, 0)).1 (zone_C_1_bs.getD 11 (0, 0)).2 t : ℝ) = (([(sliceL 80 256 256 sp_C_3_Bp_11, sliceL 80 256 256 sp_C_3_Bm_11), (sliceL 80 256 256 sp_C_4_Bp_11, sliceL 80 256 256 sp_C_4_Bm_11), (sliceL 80 256 256 sp_C_5_Bp_11, sliceL 80 256 256 sp_C_5_Bm_11), (sliceL 80 256 256 sp_C_6_Bp_11, sliceL 80 256 256 sp_C_6_Bm_11)].map fun pm => laneInt 80 pm.1 pm.2 t).sum : ℝ) := by change (laneInt 80 z_C_1_bp_11 z_C_1_bm_11 t : ℝ) = _; rw [z_C_1_bp_11_eq, z_C_1_bm_11_eq]; exact_mod_cast hsl
    rw [heq]; simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, Int.cast_add, laneInt_sliceL 80 256 256 _ _ t _ht, show 256 + t = j - 2048 by omega, sp_C_3_BpFn, sp_C_3_BmFn, sp_C_4_BpFn, sp_C_4_BmFn, sp_C_5_BpFn, sp_C_5_BmFn, sp_C_6_BpFn, sp_C_6_BmFn]; norm_num; ring
  | 12 =>
    have hsl := sum_list_laneInt (W := 80) (B := 74) (by omega) [(sliceL 80 256 256 sp_C_4_Bp_12, sliceL 80 256 256 sp_C_4_Bm_12), (sliceL 80 256 256 sp_C_5_Bp_12, sliceL 80 256 256 sp_C_5_Bm_12), (sliceL 80 256 256 sp_C_6_Bp_12, sliceL 80 256 256 sp_C_6_Bm_12)] (by norm_num) (fun pm hpm => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hpm
      rcases hpm with rfl | rfl | rfl
      · exact fun m => ⟨lane_sliceL_lt (fun k _ => (sp_C_4_B_bd 12 _).1) m, lane_sliceL_lt (fun k _ => (sp_C_4_B_bd 12 _).2) m⟩
      · exact fun m => ⟨lane_sliceL_lt (fun k _ => (sp_C_5_B_bd 12 _).1) m, lane_sliceL_lt (fun k _ => (sp_C_5_B_bd 12 _).2) m⟩
      · exact fun m => ⟨lane_sliceL_lt (fun k _ => (sp_C_6_B_bd 12 _).1) m, lane_sliceL_lt (fun k _ => (sp_C_6_B_bd 12 _).2) m⟩) t
    have heq : (laneInt 80 (zone_C_1_bs.getD 12 (0, 0)).1 (zone_C_1_bs.getD 12 (0, 0)).2 t : ℝ) = (([(sliceL 80 256 256 sp_C_4_Bp_12, sliceL 80 256 256 sp_C_4_Bm_12), (sliceL 80 256 256 sp_C_5_Bp_12, sliceL 80 256 256 sp_C_5_Bm_12), (sliceL 80 256 256 sp_C_6_Bp_12, sliceL 80 256 256 sp_C_6_Bm_12)].map fun pm => laneInt 80 pm.1 pm.2 t).sum : ℝ) := by change (laneInt 80 z_C_1_bp_12 z_C_1_bm_12 t : ℝ) = _; rw [z_C_1_bp_12_eq, z_C_1_bm_12_eq]; exact_mod_cast hsl
    rw [heq]; simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, Int.cast_add, laneInt_sliceL 80 256 256 _ _ t _ht, show 256 + t = j - 2048 by omega, sp_C_4_BpFn, sp_C_4_BmFn, sp_C_5_BpFn, sp_C_5_BmFn, sp_C_6_BpFn, sp_C_6_BmFn]; norm_num; ring
  | 13 =>
    have hsl := sum_list_laneInt (W := 80) (B := 74) (by omega) [(sliceL 80 256 256 sp_C_5_Bp_13, sliceL 80 256 256 sp_C_5_Bm_13), (sliceL 80 256 256 sp_C_6_Bp_13, sliceL 80 256 256 sp_C_6_Bm_13)] (by norm_num) (fun pm hpm => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hpm
      rcases hpm with rfl | rfl
      · exact fun m => ⟨lane_sliceL_lt (fun k _ => (sp_C_5_B_bd 13 _).1) m, lane_sliceL_lt (fun k _ => (sp_C_5_B_bd 13 _).2) m⟩
      · exact fun m => ⟨lane_sliceL_lt (fun k _ => (sp_C_6_B_bd 13 _).1) m, lane_sliceL_lt (fun k _ => (sp_C_6_B_bd 13 _).2) m⟩) t
    have heq : (laneInt 80 (zone_C_1_bs.getD 13 (0, 0)).1 (zone_C_1_bs.getD 13 (0, 0)).2 t : ℝ) = (([(sliceL 80 256 256 sp_C_5_Bp_13, sliceL 80 256 256 sp_C_5_Bm_13), (sliceL 80 256 256 sp_C_6_Bp_13, sliceL 80 256 256 sp_C_6_Bm_13)].map fun pm => laneInt 80 pm.1 pm.2 t).sum : ℝ) := by change (laneInt 80 z_C_1_bp_13 z_C_1_bm_13 t : ℝ) = _; rw [z_C_1_bp_13_eq, z_C_1_bm_13_eq]; exact_mod_cast hsl
    rw [heq]; simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, Int.cast_add, laneInt_sliceL 80 256 256 _ _ t _ht, show 256 + t = j - 2048 by omega, sp_C_5_BpFn, sp_C_5_BmFn, sp_C_6_BpFn, sp_C_6_BmFn]; norm_num
  | 14 =>
    have hsl := sum_list_laneInt (W := 80) (B := 74) (by omega) [(sliceL 80 256 256 sp_C_5_Bp_14, sliceL 80 256 256 sp_C_5_Bm_14), (sliceL 80 256 256 sp_C_6_Bp_14, sliceL 80 256 256 sp_C_6_Bm_14)] (by norm_num) (fun pm hpm => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hpm
      rcases hpm with rfl | rfl
      · exact fun m => ⟨lane_sliceL_lt (fun k _ => (sp_C_5_B_bd 14 _).1) m, lane_sliceL_lt (fun k _ => (sp_C_5_B_bd 14 _).2) m⟩
      · exact fun m => ⟨lane_sliceL_lt (fun k _ => (sp_C_6_B_bd 14 _).1) m, lane_sliceL_lt (fun k _ => (sp_C_6_B_bd 14 _).2) m⟩) t
    have heq : (laneInt 80 (zone_C_1_bs.getD 14 (0, 0)).1 (zone_C_1_bs.getD 14 (0, 0)).2 t : ℝ) = (([(sliceL 80 256 256 sp_C_5_Bp_14, sliceL 80 256 256 sp_C_5_Bm_14), (sliceL 80 256 256 sp_C_6_Bp_14, sliceL 80 256 256 sp_C_6_Bm_14)].map fun pm => laneInt 80 pm.1 pm.2 t).sum : ℝ) := by change (laneInt 80 z_C_1_bp_14 z_C_1_bm_14 t : ℝ) = _; rw [z_C_1_bp_14_eq, z_C_1_bm_14_eq]; exact_mod_cast hsl
    rw [heq]; simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, Int.cast_add, laneInt_sliceL 80 256 256 _ _ t _ht, show 256 + t = j - 2048 by omega, sp_C_5_BpFn, sp_C_5_BmFn, sp_C_6_BpFn, sp_C_6_BmFn]; norm_num
  | _ + 15 => omega

lemma shard_C_1 : ∀ y : ℝ, (2 * (2304 : ℝ) - 1) / (2 * 32) ≤ y → y ≤ (2 * (2560 : ℝ) - 1) / (2 * 32) → 0 < gsum allTriples y := by
  refine grid_cover_pos (Q := 32) (j0 := 2304) (j1 := 2560) (by omega) (by omega) fun j hj1 hj2 u hu => ?_
  set t := j - 2304 with ht_def
  have ht : t < 256 := by omega
  push_cast
  set y := (j : ℝ) / 32 + u / (2 * 32) with hy_def
  have hy_ge : (2 * (2304 : ℝ) - 1) / (2 * 32) ≤ y := by (have hjR : (2304 : ℝ) ≤ j := by exact_mod_cast hj1); rw [abs_le] at hu; dsimp [y]; linarith only [hjR, hu.1]
  have hck := checkZoneShard_sound 80 3378939767262509113522690978740 8 256 zone_C_1_bs _ zone_C_1_fs zone_C_1_ok t ht hu
  have hsum_sp := shard_C_1_sp hj1 ht ht_def
  have hlen_bs : zone_C_1_bs.length = 14 + 1 := rfl
  push_cast at hck
  simp only [hlen_bs, List.map_map, Function.comp_def, Int.cast_sum, Int.cast_mul, apply_ite Int.cast, Int.cast_zero, show (18446744073709551616 : ℝ) = 2 ^ 64 by norm_num] at hck
  rw [zone_poly_split 14 (fun i => (laneInt 80 (zone_C_1_bs.getD i (0, 0)).1 (zone_C_1_bs.getD i (0, 0)).2 t : ℝ)) _ zone_C_1_fs t u] at hck
  have hsp_rew : ∑ i ∈ range (14 + 1), (laneInt 80 (zone_C_1_bs.getD i (0, 0)).1 (zone_C_1_bs.getD i (0, 0)).2 t : ℝ) / 2 ^ 64 * u ^ i = (∑ p ∈ range (8 + 1), (laneInt 80 (sp_C_1_BpFn p) (sp_C_1_BmFn p) (j - 2048) : ℝ) / 2 ^ 64 * u ^ p) + (∑ p ∈ range (9 + 1), (laneInt 80 (sp_C_2_BpFn p) (sp_C_2_BmFn p) (j - 2048) : ℝ) / 2 ^ 64 * u ^ p) + (∑ p ∈ range (11 + 1), (laneInt 80 (sp_C_3_BpFn p) (sp_C_3_BmFn p) (j - 2048) : ℝ) / 2 ^ 64 * u ^ p) + (∑ p ∈ range (12 + 1), (laneInt 80 (sp_C_4_BpFn p) (sp_C_4_BmFn p) (j - 2048) : ℝ) / 2 ^ 64 * u ^ p) + (∑ p ∈ range (14 + 1), (laneInt 80 (sp_C_5_BpFn p) (sp_C_5_BmFn p) (j - 2048) : ℝ) / 2 ^ 64 * u ^ p) + (∑ p ∈ range (14 + 1), (laneInt 80 (sp_C_6_BpFn p) (sp_C_6_BmFn p) (j - 2048) : ℝ) / 2 ^ 64 * u ^ p) := by
    have h1 : ∀ i ∈ range (14 + 1), (laneInt 80 (zone_C_1_bs.getD i (0, 0)).1 (zone_C_1_bs.getD i (0, 0)).2 t : ℝ) / 2 ^ 64 * u ^ i = (if i < 9 then (laneInt 80 (sp_C_1_BpFn i) (sp_C_1_BmFn i) (j - 2048) : ℝ) / 2 ^ 64 * u ^ i else 0) + (if i < 10 then (laneInt 80 (sp_C_2_BpFn i) (sp_C_2_BmFn i) (j - 2048) : ℝ) / 2 ^ 64 * u ^ i else 0) + (if i < 12 then (laneInt 80 (sp_C_3_BpFn i) (sp_C_3_BmFn i) (j - 2048) : ℝ) / 2 ^ 64 * u ^ i else 0) + (if i < 13 then (laneInt 80 (sp_C_4_BpFn i) (sp_C_4_BmFn i) (j - 2048) : ℝ) / 2 ^ 64 * u ^ i else 0) + (if i < 15 then (laneInt 80 (sp_C_5_BpFn i) (sp_C_5_BmFn i) (j - 2048) : ℝ) / 2 ^ 64 * u ^ i else 0) + (if i < 15 then (laneInt 80 (sp_C_6_BpFn i) (sp_C_6_BmFn i) (j - 2048) : ℝ) / 2 ^ 64 * u ^ i else 0) := fun i hi => by rw [hsum_sp i (Finset.mem_range.mp hi)]; simp only [add_div, add_mul, ite_div, zero_div, ite_mul, zero_mul]
    rw [Finset.sum_congr rfl h1]; simp only [Finset.sum_add_distrib]
    rw [sum_range_ite_lt_C (14 + 1) (8 + 1) _ (by omega), sum_range_ite_lt_C (14 + 1) (9 + 1) _ (by omega), sum_range_ite_lt_C (14 + 1) (11 + 1) _ (by omega), sum_range_ite_lt_C (14 + 1) (12 + 1) _ (by omega), sum_range_ite_lt_C (14 + 1) (14 + 1) _ (by omega), sum_range_ite_lt_C (14 + 1) (14 + 1) _ (by omega)]
  have hg_eq := allTriples_eq_C y
  have hcTf := cT_ft_abs_le (y := y) (by linarith only [hy_ge])
  have htf_l : (0 : ℝ) ≤ ((1082747501 : ℝ) / 140737488355328) * gb (1 / 1024) 220 y := mul_nonneg (by norm_num) (by unfold gb; positivity)
  have hsp0 := sp_om_C_0 (y := y) (by linarith only [hy_ge])
  have hft0 := ft_om_C_0 (y := y) (by linarith only [hy_ge])
  have hsp1 := sp_C_1_sound (j := j) (by omega) (by omega) hu; rw [← hy_def] at hsp1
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
  simp only [zone_C_1_fs, List.map_nil, List.sum_nil, add_zero] at hck
  rw [hsp_rew] at hck
  simp only [lane_zero, Nat.cast_zero, zero_div, add_zero] at hck
  linarith only [hck, hg_eq, htf_l, (abs_le.mp hcTf).1, (abs_le.mp hsp0).1, (abs_le.mp hft0).1, (abs_le.mp hsp1).1, (abs_le.mp hft1).1, (abs_le.mp hsp2).1, (abs_le.mp hft2).1, (abs_le.mp hsp3).1, (abs_le.mp hft3).1, (abs_le.mp hsp4).1, (abs_le.mp hft4).1, (abs_le.mp hsp5).1, (abs_le.mp hft5).1, (abs_le.mp hsp6).1, (abs_le.mp hft6).1, (abs_le.mp hsp7).1, (abs_le.mp hft7).1, (abs_le.mp hsp8).1, (abs_le.mp hft8).1, (abs_le.mp hsp9).1, (abs_le.mp hft9).1, (abs_le.mp hsp10).1, (abs_le.mp hft10).1, (abs_le.mp hsp11).1, (abs_le.mp hft11).1]

private lemma shard_C_2_sp {j t : ℕ} (_hj1 : 2560 ≤ j) (_ht : t < 256) (_ht_eq : t = j - 2560) :
    ∀ i < 15, (laneInt 80 (zone_C_2_bs.getD i (0, 0)).1 (zone_C_2_bs.getD i (0, 0)).2 t : ℝ) = (if i < 9 then (laneInt 80 (sp_C_1_BpFn i) (sp_C_1_BmFn i) (j - 2048) : ℝ) else 0) + (if i < 10 then (laneInt 80 (sp_C_2_BpFn i) (sp_C_2_BmFn i) (j - 2048) : ℝ) else 0) + (if i < 12 then (laneInt 80 (sp_C_3_BpFn i) (sp_C_3_BmFn i) (j - 2048) : ℝ) else 0) + (if i < 13 then (laneInt 80 (sp_C_4_BpFn i) (sp_C_4_BmFn i) (j - 2048) : ℝ) else 0) + (if i < 15 then (laneInt 80 (sp_C_5_BpFn i) (sp_C_5_BmFn i) (j - 2048) : ℝ) else 0) + (if i < 15 then (laneInt 80 (sp_C_6_BpFn i) (sp_C_6_BmFn i) (j - 2048) : ℝ) else 0) := by
  intro i hi; match i with
  | 0 =>
    have hsl := sum_list_laneInt (W := 80) (B := 74) (by omega) [(sliceL 80 512 256 sp_C_1_Bp_0, sliceL 80 512 256 sp_C_1_Bm_0), (sliceL 80 512 256 sp_C_2_Bp_0, sliceL 80 512 256 sp_C_2_Bm_0), (sliceL 80 512 256 sp_C_3_Bp_0, sliceL 80 512 256 sp_C_3_Bm_0), (sliceL 80 512 256 sp_C_4_Bp_0, sliceL 80 512 256 sp_C_4_Bm_0), (sliceL 80 512 256 sp_C_5_Bp_0, sliceL 80 512 256 sp_C_5_Bm_0), (sliceL 80 512 256 sp_C_6_Bp_0, sliceL 80 512 256 sp_C_6_Bm_0)] (by norm_num) (fun pm hpm => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hpm
      rcases hpm with rfl | rfl | rfl | rfl | rfl | rfl
      · exact fun m => ⟨lane_sliceL_lt (fun k _ => (sp_C_1_B_bd 0 _).1) m, lane_sliceL_lt (fun k _ => (sp_C_1_B_bd 0 _).2) m⟩
      · exact fun m => ⟨lane_sliceL_lt (fun k _ => (sp_C_2_B_bd 0 _).1) m, lane_sliceL_lt (fun k _ => (sp_C_2_B_bd 0 _).2) m⟩
      · exact fun m => ⟨lane_sliceL_lt (fun k _ => (sp_C_3_B_bd 0 _).1) m, lane_sliceL_lt (fun k _ => (sp_C_3_B_bd 0 _).2) m⟩
      · exact fun m => ⟨lane_sliceL_lt (fun k _ => (sp_C_4_B_bd 0 _).1) m, lane_sliceL_lt (fun k _ => (sp_C_4_B_bd 0 _).2) m⟩
      · exact fun m => ⟨lane_sliceL_lt (fun k _ => (sp_C_5_B_bd 0 _).1) m, lane_sliceL_lt (fun k _ => (sp_C_5_B_bd 0 _).2) m⟩
      · exact fun m => ⟨lane_sliceL_lt (fun k _ => (sp_C_6_B_bd 0 _).1) m, lane_sliceL_lt (fun k _ => (sp_C_6_B_bd 0 _).2) m⟩) t
    have heq : (laneInt 80 (zone_C_2_bs.getD 0 (0, 0)).1 (zone_C_2_bs.getD 0 (0, 0)).2 t : ℝ) = (([(sliceL 80 512 256 sp_C_1_Bp_0, sliceL 80 512 256 sp_C_1_Bm_0), (sliceL 80 512 256 sp_C_2_Bp_0, sliceL 80 512 256 sp_C_2_Bm_0), (sliceL 80 512 256 sp_C_3_Bp_0, sliceL 80 512 256 sp_C_3_Bm_0), (sliceL 80 512 256 sp_C_4_Bp_0, sliceL 80 512 256 sp_C_4_Bm_0), (sliceL 80 512 256 sp_C_5_Bp_0, sliceL 80 512 256 sp_C_5_Bm_0), (sliceL 80 512 256 sp_C_6_Bp_0, sliceL 80 512 256 sp_C_6_Bm_0)].map fun pm => laneInt 80 pm.1 pm.2 t).sum : ℝ) := by change (laneInt 80 z_C_2_bp_0 z_C_2_bm_0 t : ℝ) = _; rw [z_C_2_bp_0_eq, z_C_2_bm_0_eq]; exact_mod_cast hsl
    rw [heq]; simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, Int.cast_add, laneInt_sliceL 80 512 256 _ _ t _ht, show 512 + t = j - 2048 by omega, sp_C_1_BpFn, sp_C_1_BmFn, sp_C_2_BpFn, sp_C_2_BmFn, sp_C_3_BpFn, sp_C_3_BmFn, sp_C_4_BpFn, sp_C_4_BmFn, sp_C_5_BpFn, sp_C_5_BmFn, sp_C_6_BpFn, sp_C_6_BmFn]; norm_num; ring
  | 1 =>
    have hsl := sum_list_laneInt (W := 80) (B := 74) (by omega) [(sliceL 80 512 256 sp_C_1_Bp_1, sliceL 80 512 256 sp_C_1_Bm_1), (sliceL 80 512 256 sp_C_2_Bp_1, sliceL 80 512 256 sp_C_2_Bm_1), (sliceL 80 512 256 sp_C_3_Bp_1, sliceL 80 512 256 sp_C_3_Bm_1), (sliceL 80 512 256 sp_C_4_Bp_1, sliceL 80 512 256 sp_C_4_Bm_1), (sliceL 80 512 256 sp_C_5_Bp_1, sliceL 80 512 256 sp_C_5_Bm_1), (sliceL 80 512 256 sp_C_6_Bp_1, sliceL 80 512 256 sp_C_6_Bm_1)] (by norm_num) (fun pm hpm => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hpm
      rcases hpm with rfl | rfl | rfl | rfl | rfl | rfl
      · exact fun m => ⟨lane_sliceL_lt (fun k _ => (sp_C_1_B_bd 1 _).1) m, lane_sliceL_lt (fun k _ => (sp_C_1_B_bd 1 _).2) m⟩
      · exact fun m => ⟨lane_sliceL_lt (fun k _ => (sp_C_2_B_bd 1 _).1) m, lane_sliceL_lt (fun k _ => (sp_C_2_B_bd 1 _).2) m⟩
      · exact fun m => ⟨lane_sliceL_lt (fun k _ => (sp_C_3_B_bd 1 _).1) m, lane_sliceL_lt (fun k _ => (sp_C_3_B_bd 1 _).2) m⟩
      · exact fun m => ⟨lane_sliceL_lt (fun k _ => (sp_C_4_B_bd 1 _).1) m, lane_sliceL_lt (fun k _ => (sp_C_4_B_bd 1 _).2) m⟩
      · exact fun m => ⟨lane_sliceL_lt (fun k _ => (sp_C_5_B_bd 1 _).1) m, lane_sliceL_lt (fun k _ => (sp_C_5_B_bd 1 _).2) m⟩
      · exact fun m => ⟨lane_sliceL_lt (fun k _ => (sp_C_6_B_bd 1 _).1) m, lane_sliceL_lt (fun k _ => (sp_C_6_B_bd 1 _).2) m⟩) t
    have heq : (laneInt 80 (zone_C_2_bs.getD 1 (0, 0)).1 (zone_C_2_bs.getD 1 (0, 0)).2 t : ℝ) = (([(sliceL 80 512 256 sp_C_1_Bp_1, sliceL 80 512 256 sp_C_1_Bm_1), (sliceL 80 512 256 sp_C_2_Bp_1, sliceL 80 512 256 sp_C_2_Bm_1), (sliceL 80 512 256 sp_C_3_Bp_1, sliceL 80 512 256 sp_C_3_Bm_1), (sliceL 80 512 256 sp_C_4_Bp_1, sliceL 80 512 256 sp_C_4_Bm_1), (sliceL 80 512 256 sp_C_5_Bp_1, sliceL 80 512 256 sp_C_5_Bm_1), (sliceL 80 512 256 sp_C_6_Bp_1, sliceL 80 512 256 sp_C_6_Bm_1)].map fun pm => laneInt 80 pm.1 pm.2 t).sum : ℝ) := by change (laneInt 80 z_C_2_bp_1 z_C_2_bm_1 t : ℝ) = _; rw [z_C_2_bp_1_eq, z_C_2_bm_1_eq]; exact_mod_cast hsl
    rw [heq]; simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, Int.cast_add, laneInt_sliceL 80 512 256 _ _ t _ht, show 512 + t = j - 2048 by omega, sp_C_1_BpFn, sp_C_1_BmFn, sp_C_2_BpFn, sp_C_2_BmFn, sp_C_3_BpFn, sp_C_3_BmFn, sp_C_4_BpFn, sp_C_4_BmFn, sp_C_5_BpFn, sp_C_5_BmFn, sp_C_6_BpFn, sp_C_6_BmFn]; norm_num; ring
  | 2 =>
    have hsl := sum_list_laneInt (W := 80) (B := 74) (by omega) [(sliceL 80 512 256 sp_C_1_Bp_2, sliceL 80 512 256 sp_C_1_Bm_2), (sliceL 80 512 256 sp_C_2_Bp_2, sliceL 80 512 256 sp_C_2_Bm_2), (sliceL 80 512 256 sp_C_3_Bp_2, sliceL 80 512 256 sp_C_3_Bm_2), (sliceL 80 512 256 sp_C_4_Bp_2, sliceL 80 512 256 sp_C_4_Bm_2), (sliceL 80 512 256 sp_C_5_Bp_2, sliceL 80 512 256 sp_C_5_Bm_2), (sliceL 80 512 256 sp_C_6_Bp_2, sliceL 80 512 256 sp_C_6_Bm_2)] (by norm_num) (fun pm hpm => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hpm
      rcases hpm with rfl | rfl | rfl | rfl | rfl | rfl
      · exact fun m => ⟨lane_sliceL_lt (fun k _ => (sp_C_1_B_bd 2 _).1) m, lane_sliceL_lt (fun k _ => (sp_C_1_B_bd 2 _).2) m⟩
      · exact fun m => ⟨lane_sliceL_lt (fun k _ => (sp_C_2_B_bd 2 _).1) m, lane_sliceL_lt (fun k _ => (sp_C_2_B_bd 2 _).2) m⟩
      · exact fun m => ⟨lane_sliceL_lt (fun k _ => (sp_C_3_B_bd 2 _).1) m, lane_sliceL_lt (fun k _ => (sp_C_3_B_bd 2 _).2) m⟩
      · exact fun m => ⟨lane_sliceL_lt (fun k _ => (sp_C_4_B_bd 2 _).1) m, lane_sliceL_lt (fun k _ => (sp_C_4_B_bd 2 _).2) m⟩
      · exact fun m => ⟨lane_sliceL_lt (fun k _ => (sp_C_5_B_bd 2 _).1) m, lane_sliceL_lt (fun k _ => (sp_C_5_B_bd 2 _).2) m⟩
      · exact fun m => ⟨lane_sliceL_lt (fun k _ => (sp_C_6_B_bd 2 _).1) m, lane_sliceL_lt (fun k _ => (sp_C_6_B_bd 2 _).2) m⟩) t
    have heq : (laneInt 80 (zone_C_2_bs.getD 2 (0, 0)).1 (zone_C_2_bs.getD 2 (0, 0)).2 t : ℝ) = (([(sliceL 80 512 256 sp_C_1_Bp_2, sliceL 80 512 256 sp_C_1_Bm_2), (sliceL 80 512 256 sp_C_2_Bp_2, sliceL 80 512 256 sp_C_2_Bm_2), (sliceL 80 512 256 sp_C_3_Bp_2, sliceL 80 512 256 sp_C_3_Bm_2), (sliceL 80 512 256 sp_C_4_Bp_2, sliceL 80 512 256 sp_C_4_Bm_2), (sliceL 80 512 256 sp_C_5_Bp_2, sliceL 80 512 256 sp_C_5_Bm_2), (sliceL 80 512 256 sp_C_6_Bp_2, sliceL 80 512 256 sp_C_6_Bm_2)].map fun pm => laneInt 80 pm.1 pm.2 t).sum : ℝ) := by change (laneInt 80 z_C_2_bp_2 z_C_2_bm_2 t : ℝ) = _; rw [z_C_2_bp_2_eq, z_C_2_bm_2_eq]; exact_mod_cast hsl
    rw [heq]; simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, Int.cast_add, laneInt_sliceL 80 512 256 _ _ t _ht, show 512 + t = j - 2048 by omega, sp_C_1_BpFn, sp_C_1_BmFn, sp_C_2_BpFn, sp_C_2_BmFn, sp_C_3_BpFn, sp_C_3_BmFn, sp_C_4_BpFn, sp_C_4_BmFn, sp_C_5_BpFn, sp_C_5_BmFn, sp_C_6_BpFn, sp_C_6_BmFn]; norm_num; ring
  | 3 =>
    have hsl := sum_list_laneInt (W := 80) (B := 74) (by omega) [(sliceL 80 512 256 sp_C_1_Bp_3, sliceL 80 512 256 sp_C_1_Bm_3), (sliceL 80 512 256 sp_C_2_Bp_3, sliceL 80 512 256 sp_C_2_Bm_3), (sliceL 80 512 256 sp_C_3_Bp_3, sliceL 80 512 256 sp_C_3_Bm_3), (sliceL 80 512 256 sp_C_4_Bp_3, sliceL 80 512 256 sp_C_4_Bm_3), (sliceL 80 512 256 sp_C_5_Bp_3, sliceL 80 512 256 sp_C_5_Bm_3), (sliceL 80 512 256 sp_C_6_Bp_3, sliceL 80 512 256 sp_C_6_Bm_3)] (by norm_num) (fun pm hpm => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hpm
      rcases hpm with rfl | rfl | rfl | rfl | rfl | rfl
      · exact fun m => ⟨lane_sliceL_lt (fun k _ => (sp_C_1_B_bd 3 _).1) m, lane_sliceL_lt (fun k _ => (sp_C_1_B_bd 3 _).2) m⟩
      · exact fun m => ⟨lane_sliceL_lt (fun k _ => (sp_C_2_B_bd 3 _).1) m, lane_sliceL_lt (fun k _ => (sp_C_2_B_bd 3 _).2) m⟩
      · exact fun m => ⟨lane_sliceL_lt (fun k _ => (sp_C_3_B_bd 3 _).1) m, lane_sliceL_lt (fun k _ => (sp_C_3_B_bd 3 _).2) m⟩
      · exact fun m => ⟨lane_sliceL_lt (fun k _ => (sp_C_4_B_bd 3 _).1) m, lane_sliceL_lt (fun k _ => (sp_C_4_B_bd 3 _).2) m⟩
      · exact fun m => ⟨lane_sliceL_lt (fun k _ => (sp_C_5_B_bd 3 _).1) m, lane_sliceL_lt (fun k _ => (sp_C_5_B_bd 3 _).2) m⟩
      · exact fun m => ⟨lane_sliceL_lt (fun k _ => (sp_C_6_B_bd 3 _).1) m, lane_sliceL_lt (fun k _ => (sp_C_6_B_bd 3 _).2) m⟩) t
    have heq : (laneInt 80 (zone_C_2_bs.getD 3 (0, 0)).1 (zone_C_2_bs.getD 3 (0, 0)).2 t : ℝ) = (([(sliceL 80 512 256 sp_C_1_Bp_3, sliceL 80 512 256 sp_C_1_Bm_3), (sliceL 80 512 256 sp_C_2_Bp_3, sliceL 80 512 256 sp_C_2_Bm_3), (sliceL 80 512 256 sp_C_3_Bp_3, sliceL 80 512 256 sp_C_3_Bm_3), (sliceL 80 512 256 sp_C_4_Bp_3, sliceL 80 512 256 sp_C_4_Bm_3), (sliceL 80 512 256 sp_C_5_Bp_3, sliceL 80 512 256 sp_C_5_Bm_3), (sliceL 80 512 256 sp_C_6_Bp_3, sliceL 80 512 256 sp_C_6_Bm_3)].map fun pm => laneInt 80 pm.1 pm.2 t).sum : ℝ) := by change (laneInt 80 z_C_2_bp_3 z_C_2_bm_3 t : ℝ) = _; rw [z_C_2_bp_3_eq, z_C_2_bm_3_eq]; exact_mod_cast hsl
    rw [heq]; simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, Int.cast_add, laneInt_sliceL 80 512 256 _ _ t _ht, show 512 + t = j - 2048 by omega, sp_C_1_BpFn, sp_C_1_BmFn, sp_C_2_BpFn, sp_C_2_BmFn, sp_C_3_BpFn, sp_C_3_BmFn, sp_C_4_BpFn, sp_C_4_BmFn, sp_C_5_BpFn, sp_C_5_BmFn, sp_C_6_BpFn, sp_C_6_BmFn]; norm_num; ring
  | 4 =>
    have hsl := sum_list_laneInt (W := 80) (B := 74) (by omega) [(sliceL 80 512 256 sp_C_1_Bp_4, sliceL 80 512 256 sp_C_1_Bm_4), (sliceL 80 512 256 sp_C_2_Bp_4, sliceL 80 512 256 sp_C_2_Bm_4), (sliceL 80 512 256 sp_C_3_Bp_4, sliceL 80 512 256 sp_C_3_Bm_4), (sliceL 80 512 256 sp_C_4_Bp_4, sliceL 80 512 256 sp_C_4_Bm_4), (sliceL 80 512 256 sp_C_5_Bp_4, sliceL 80 512 256 sp_C_5_Bm_4), (sliceL 80 512 256 sp_C_6_Bp_4, sliceL 80 512 256 sp_C_6_Bm_4)] (by norm_num) (fun pm hpm => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hpm
      rcases hpm with rfl | rfl | rfl | rfl | rfl | rfl
      · exact fun m => ⟨lane_sliceL_lt (fun k _ => (sp_C_1_B_bd 4 _).1) m, lane_sliceL_lt (fun k _ => (sp_C_1_B_bd 4 _).2) m⟩
      · exact fun m => ⟨lane_sliceL_lt (fun k _ => (sp_C_2_B_bd 4 _).1) m, lane_sliceL_lt (fun k _ => (sp_C_2_B_bd 4 _).2) m⟩
      · exact fun m => ⟨lane_sliceL_lt (fun k _ => (sp_C_3_B_bd 4 _).1) m, lane_sliceL_lt (fun k _ => (sp_C_3_B_bd 4 _).2) m⟩
      · exact fun m => ⟨lane_sliceL_lt (fun k _ => (sp_C_4_B_bd 4 _).1) m, lane_sliceL_lt (fun k _ => (sp_C_4_B_bd 4 _).2) m⟩
      · exact fun m => ⟨lane_sliceL_lt (fun k _ => (sp_C_5_B_bd 4 _).1) m, lane_sliceL_lt (fun k _ => (sp_C_5_B_bd 4 _).2) m⟩
      · exact fun m => ⟨lane_sliceL_lt (fun k _ => (sp_C_6_B_bd 4 _).1) m, lane_sliceL_lt (fun k _ => (sp_C_6_B_bd 4 _).2) m⟩) t
    have heq : (laneInt 80 (zone_C_2_bs.getD 4 (0, 0)).1 (zone_C_2_bs.getD 4 (0, 0)).2 t : ℝ) = (([(sliceL 80 512 256 sp_C_1_Bp_4, sliceL 80 512 256 sp_C_1_Bm_4), (sliceL 80 512 256 sp_C_2_Bp_4, sliceL 80 512 256 sp_C_2_Bm_4), (sliceL 80 512 256 sp_C_3_Bp_4, sliceL 80 512 256 sp_C_3_Bm_4), (sliceL 80 512 256 sp_C_4_Bp_4, sliceL 80 512 256 sp_C_4_Bm_4), (sliceL 80 512 256 sp_C_5_Bp_4, sliceL 80 512 256 sp_C_5_Bm_4), (sliceL 80 512 256 sp_C_6_Bp_4, sliceL 80 512 256 sp_C_6_Bm_4)].map fun pm => laneInt 80 pm.1 pm.2 t).sum : ℝ) := by change (laneInt 80 z_C_2_bp_4 z_C_2_bm_4 t : ℝ) = _; rw [z_C_2_bp_4_eq, z_C_2_bm_4_eq]; exact_mod_cast hsl
    rw [heq]; simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, Int.cast_add, laneInt_sliceL 80 512 256 _ _ t _ht, show 512 + t = j - 2048 by omega, sp_C_1_BpFn, sp_C_1_BmFn, sp_C_2_BpFn, sp_C_2_BmFn, sp_C_3_BpFn, sp_C_3_BmFn, sp_C_4_BpFn, sp_C_4_BmFn, sp_C_5_BpFn, sp_C_5_BmFn, sp_C_6_BpFn, sp_C_6_BmFn]; norm_num; ring
  | 5 =>
    have hsl := sum_list_laneInt (W := 80) (B := 74) (by omega) [(sliceL 80 512 256 sp_C_1_Bp_5, sliceL 80 512 256 sp_C_1_Bm_5), (sliceL 80 512 256 sp_C_2_Bp_5, sliceL 80 512 256 sp_C_2_Bm_5), (sliceL 80 512 256 sp_C_3_Bp_5, sliceL 80 512 256 sp_C_3_Bm_5), (sliceL 80 512 256 sp_C_4_Bp_5, sliceL 80 512 256 sp_C_4_Bm_5), (sliceL 80 512 256 sp_C_5_Bp_5, sliceL 80 512 256 sp_C_5_Bm_5), (sliceL 80 512 256 sp_C_6_Bp_5, sliceL 80 512 256 sp_C_6_Bm_5)] (by norm_num) (fun pm hpm => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hpm
      rcases hpm with rfl | rfl | rfl | rfl | rfl | rfl
      · exact fun m => ⟨lane_sliceL_lt (fun k _ => (sp_C_1_B_bd 5 _).1) m, lane_sliceL_lt (fun k _ => (sp_C_1_B_bd 5 _).2) m⟩
      · exact fun m => ⟨lane_sliceL_lt (fun k _ => (sp_C_2_B_bd 5 _).1) m, lane_sliceL_lt (fun k _ => (sp_C_2_B_bd 5 _).2) m⟩
      · exact fun m => ⟨lane_sliceL_lt (fun k _ => (sp_C_3_B_bd 5 _).1) m, lane_sliceL_lt (fun k _ => (sp_C_3_B_bd 5 _).2) m⟩
      · exact fun m => ⟨lane_sliceL_lt (fun k _ => (sp_C_4_B_bd 5 _).1) m, lane_sliceL_lt (fun k _ => (sp_C_4_B_bd 5 _).2) m⟩
      · exact fun m => ⟨lane_sliceL_lt (fun k _ => (sp_C_5_B_bd 5 _).1) m, lane_sliceL_lt (fun k _ => (sp_C_5_B_bd 5 _).2) m⟩
      · exact fun m => ⟨lane_sliceL_lt (fun k _ => (sp_C_6_B_bd 5 _).1) m, lane_sliceL_lt (fun k _ => (sp_C_6_B_bd 5 _).2) m⟩) t
    have heq : (laneInt 80 (zone_C_2_bs.getD 5 (0, 0)).1 (zone_C_2_bs.getD 5 (0, 0)).2 t : ℝ) = (([(sliceL 80 512 256 sp_C_1_Bp_5, sliceL 80 512 256 sp_C_1_Bm_5), (sliceL 80 512 256 sp_C_2_Bp_5, sliceL 80 512 256 sp_C_2_Bm_5), (sliceL 80 512 256 sp_C_3_Bp_5, sliceL 80 512 256 sp_C_3_Bm_5), (sliceL 80 512 256 sp_C_4_Bp_5, sliceL 80 512 256 sp_C_4_Bm_5), (sliceL 80 512 256 sp_C_5_Bp_5, sliceL 80 512 256 sp_C_5_Bm_5), (sliceL 80 512 256 sp_C_6_Bp_5, sliceL 80 512 256 sp_C_6_Bm_5)].map fun pm => laneInt 80 pm.1 pm.2 t).sum : ℝ) := by change (laneInt 80 z_C_2_bp_5 z_C_2_bm_5 t : ℝ) = _; rw [z_C_2_bp_5_eq, z_C_2_bm_5_eq]; exact_mod_cast hsl
    rw [heq]; simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, Int.cast_add, laneInt_sliceL 80 512 256 _ _ t _ht, show 512 + t = j - 2048 by omega, sp_C_1_BpFn, sp_C_1_BmFn, sp_C_2_BpFn, sp_C_2_BmFn, sp_C_3_BpFn, sp_C_3_BmFn, sp_C_4_BpFn, sp_C_4_BmFn, sp_C_5_BpFn, sp_C_5_BmFn, sp_C_6_BpFn, sp_C_6_BmFn]; norm_num; ring
  | 6 =>
    have hsl := sum_list_laneInt (W := 80) (B := 74) (by omega) [(sliceL 80 512 256 sp_C_1_Bp_6, sliceL 80 512 256 sp_C_1_Bm_6), (sliceL 80 512 256 sp_C_2_Bp_6, sliceL 80 512 256 sp_C_2_Bm_6), (sliceL 80 512 256 sp_C_3_Bp_6, sliceL 80 512 256 sp_C_3_Bm_6), (sliceL 80 512 256 sp_C_4_Bp_6, sliceL 80 512 256 sp_C_4_Bm_6), (sliceL 80 512 256 sp_C_5_Bp_6, sliceL 80 512 256 sp_C_5_Bm_6), (sliceL 80 512 256 sp_C_6_Bp_6, sliceL 80 512 256 sp_C_6_Bm_6)] (by norm_num) (fun pm hpm => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hpm
      rcases hpm with rfl | rfl | rfl | rfl | rfl | rfl
      · exact fun m => ⟨lane_sliceL_lt (fun k _ => (sp_C_1_B_bd 6 _).1) m, lane_sliceL_lt (fun k _ => (sp_C_1_B_bd 6 _).2) m⟩
      · exact fun m => ⟨lane_sliceL_lt (fun k _ => (sp_C_2_B_bd 6 _).1) m, lane_sliceL_lt (fun k _ => (sp_C_2_B_bd 6 _).2) m⟩
      · exact fun m => ⟨lane_sliceL_lt (fun k _ => (sp_C_3_B_bd 6 _).1) m, lane_sliceL_lt (fun k _ => (sp_C_3_B_bd 6 _).2) m⟩
      · exact fun m => ⟨lane_sliceL_lt (fun k _ => (sp_C_4_B_bd 6 _).1) m, lane_sliceL_lt (fun k _ => (sp_C_4_B_bd 6 _).2) m⟩
      · exact fun m => ⟨lane_sliceL_lt (fun k _ => (sp_C_5_B_bd 6 _).1) m, lane_sliceL_lt (fun k _ => (sp_C_5_B_bd 6 _).2) m⟩
      · exact fun m => ⟨lane_sliceL_lt (fun k _ => (sp_C_6_B_bd 6 _).1) m, lane_sliceL_lt (fun k _ => (sp_C_6_B_bd 6 _).2) m⟩) t
    have heq : (laneInt 80 (zone_C_2_bs.getD 6 (0, 0)).1 (zone_C_2_bs.getD 6 (0, 0)).2 t : ℝ) = (([(sliceL 80 512 256 sp_C_1_Bp_6, sliceL 80 512 256 sp_C_1_Bm_6), (sliceL 80 512 256 sp_C_2_Bp_6, sliceL 80 512 256 sp_C_2_Bm_6), (sliceL 80 512 256 sp_C_3_Bp_6, sliceL 80 512 256 sp_C_3_Bm_6), (sliceL 80 512 256 sp_C_4_Bp_6, sliceL 80 512 256 sp_C_4_Bm_6), (sliceL 80 512 256 sp_C_5_Bp_6, sliceL 80 512 256 sp_C_5_Bm_6), (sliceL 80 512 256 sp_C_6_Bp_6, sliceL 80 512 256 sp_C_6_Bm_6)].map fun pm => laneInt 80 pm.1 pm.2 t).sum : ℝ) := by change (laneInt 80 z_C_2_bp_6 z_C_2_bm_6 t : ℝ) = _; rw [z_C_2_bp_6_eq, z_C_2_bm_6_eq]; exact_mod_cast hsl
    rw [heq]; simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, Int.cast_add, laneInt_sliceL 80 512 256 _ _ t _ht, show 512 + t = j - 2048 by omega, sp_C_1_BpFn, sp_C_1_BmFn, sp_C_2_BpFn, sp_C_2_BmFn, sp_C_3_BpFn, sp_C_3_BmFn, sp_C_4_BpFn, sp_C_4_BmFn, sp_C_5_BpFn, sp_C_5_BmFn, sp_C_6_BpFn, sp_C_6_BmFn]; norm_num; ring
  | 7 =>
    have hsl := sum_list_laneInt (W := 80) (B := 74) (by omega) [(sliceL 80 512 256 sp_C_1_Bp_7, sliceL 80 512 256 sp_C_1_Bm_7), (sliceL 80 512 256 sp_C_2_Bp_7, sliceL 80 512 256 sp_C_2_Bm_7), (sliceL 80 512 256 sp_C_3_Bp_7, sliceL 80 512 256 sp_C_3_Bm_7), (sliceL 80 512 256 sp_C_4_Bp_7, sliceL 80 512 256 sp_C_4_Bm_7), (sliceL 80 512 256 sp_C_5_Bp_7, sliceL 80 512 256 sp_C_5_Bm_7), (sliceL 80 512 256 sp_C_6_Bp_7, sliceL 80 512 256 sp_C_6_Bm_7)] (by norm_num) (fun pm hpm => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hpm
      rcases hpm with rfl | rfl | rfl | rfl | rfl | rfl
      · exact fun m => ⟨lane_sliceL_lt (fun k _ => (sp_C_1_B_bd 7 _).1) m, lane_sliceL_lt (fun k _ => (sp_C_1_B_bd 7 _).2) m⟩
      · exact fun m => ⟨lane_sliceL_lt (fun k _ => (sp_C_2_B_bd 7 _).1) m, lane_sliceL_lt (fun k _ => (sp_C_2_B_bd 7 _).2) m⟩
      · exact fun m => ⟨lane_sliceL_lt (fun k _ => (sp_C_3_B_bd 7 _).1) m, lane_sliceL_lt (fun k _ => (sp_C_3_B_bd 7 _).2) m⟩
      · exact fun m => ⟨lane_sliceL_lt (fun k _ => (sp_C_4_B_bd 7 _).1) m, lane_sliceL_lt (fun k _ => (sp_C_4_B_bd 7 _).2) m⟩
      · exact fun m => ⟨lane_sliceL_lt (fun k _ => (sp_C_5_B_bd 7 _).1) m, lane_sliceL_lt (fun k _ => (sp_C_5_B_bd 7 _).2) m⟩
      · exact fun m => ⟨lane_sliceL_lt (fun k _ => (sp_C_6_B_bd 7 _).1) m, lane_sliceL_lt (fun k _ => (sp_C_6_B_bd 7 _).2) m⟩) t
    have heq : (laneInt 80 (zone_C_2_bs.getD 7 (0, 0)).1 (zone_C_2_bs.getD 7 (0, 0)).2 t : ℝ) = (([(sliceL 80 512 256 sp_C_1_Bp_7, sliceL 80 512 256 sp_C_1_Bm_7), (sliceL 80 512 256 sp_C_2_Bp_7, sliceL 80 512 256 sp_C_2_Bm_7), (sliceL 80 512 256 sp_C_3_Bp_7, sliceL 80 512 256 sp_C_3_Bm_7), (sliceL 80 512 256 sp_C_4_Bp_7, sliceL 80 512 256 sp_C_4_Bm_7), (sliceL 80 512 256 sp_C_5_Bp_7, sliceL 80 512 256 sp_C_5_Bm_7), (sliceL 80 512 256 sp_C_6_Bp_7, sliceL 80 512 256 sp_C_6_Bm_7)].map fun pm => laneInt 80 pm.1 pm.2 t).sum : ℝ) := by change (laneInt 80 z_C_2_bp_7 z_C_2_bm_7 t : ℝ) = _; rw [z_C_2_bp_7_eq, z_C_2_bm_7_eq]; exact_mod_cast hsl
    rw [heq]; simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, Int.cast_add, laneInt_sliceL 80 512 256 _ _ t _ht, show 512 + t = j - 2048 by omega, sp_C_1_BpFn, sp_C_1_BmFn, sp_C_2_BpFn, sp_C_2_BmFn, sp_C_3_BpFn, sp_C_3_BmFn, sp_C_4_BpFn, sp_C_4_BmFn, sp_C_5_BpFn, sp_C_5_BmFn, sp_C_6_BpFn, sp_C_6_BmFn]; norm_num; ring
  | 8 =>
    have hsl := sum_list_laneInt (W := 80) (B := 74) (by omega) [(sliceL 80 512 256 sp_C_1_Bp_8, sliceL 80 512 256 sp_C_1_Bm_8), (sliceL 80 512 256 sp_C_2_Bp_8, sliceL 80 512 256 sp_C_2_Bm_8), (sliceL 80 512 256 sp_C_3_Bp_8, sliceL 80 512 256 sp_C_3_Bm_8), (sliceL 80 512 256 sp_C_4_Bp_8, sliceL 80 512 256 sp_C_4_Bm_8), (sliceL 80 512 256 sp_C_5_Bp_8, sliceL 80 512 256 sp_C_5_Bm_8), (sliceL 80 512 256 sp_C_6_Bp_8, sliceL 80 512 256 sp_C_6_Bm_8)] (by norm_num) (fun pm hpm => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hpm
      rcases hpm with rfl | rfl | rfl | rfl | rfl | rfl
      · exact fun m => ⟨lane_sliceL_lt (fun k _ => (sp_C_1_B_bd 8 _).1) m, lane_sliceL_lt (fun k _ => (sp_C_1_B_bd 8 _).2) m⟩
      · exact fun m => ⟨lane_sliceL_lt (fun k _ => (sp_C_2_B_bd 8 _).1) m, lane_sliceL_lt (fun k _ => (sp_C_2_B_bd 8 _).2) m⟩
      · exact fun m => ⟨lane_sliceL_lt (fun k _ => (sp_C_3_B_bd 8 _).1) m, lane_sliceL_lt (fun k _ => (sp_C_3_B_bd 8 _).2) m⟩
      · exact fun m => ⟨lane_sliceL_lt (fun k _ => (sp_C_4_B_bd 8 _).1) m, lane_sliceL_lt (fun k _ => (sp_C_4_B_bd 8 _).2) m⟩
      · exact fun m => ⟨lane_sliceL_lt (fun k _ => (sp_C_5_B_bd 8 _).1) m, lane_sliceL_lt (fun k _ => (sp_C_5_B_bd 8 _).2) m⟩
      · exact fun m => ⟨lane_sliceL_lt (fun k _ => (sp_C_6_B_bd 8 _).1) m, lane_sliceL_lt (fun k _ => (sp_C_6_B_bd 8 _).2) m⟩) t
    have heq : (laneInt 80 (zone_C_2_bs.getD 8 (0, 0)).1 (zone_C_2_bs.getD 8 (0, 0)).2 t : ℝ) = (([(sliceL 80 512 256 sp_C_1_Bp_8, sliceL 80 512 256 sp_C_1_Bm_8), (sliceL 80 512 256 sp_C_2_Bp_8, sliceL 80 512 256 sp_C_2_Bm_8), (sliceL 80 512 256 sp_C_3_Bp_8, sliceL 80 512 256 sp_C_3_Bm_8), (sliceL 80 512 256 sp_C_4_Bp_8, sliceL 80 512 256 sp_C_4_Bm_8), (sliceL 80 512 256 sp_C_5_Bp_8, sliceL 80 512 256 sp_C_5_Bm_8), (sliceL 80 512 256 sp_C_6_Bp_8, sliceL 80 512 256 sp_C_6_Bm_8)].map fun pm => laneInt 80 pm.1 pm.2 t).sum : ℝ) := by change (laneInt 80 z_C_2_bp_8 z_C_2_bm_8 t : ℝ) = _; rw [z_C_2_bp_8_eq, z_C_2_bm_8_eq]; exact_mod_cast hsl
    rw [heq]; simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, Int.cast_add, laneInt_sliceL 80 512 256 _ _ t _ht, show 512 + t = j - 2048 by omega, sp_C_1_BpFn, sp_C_1_BmFn, sp_C_2_BpFn, sp_C_2_BmFn, sp_C_3_BpFn, sp_C_3_BmFn, sp_C_4_BpFn, sp_C_4_BmFn, sp_C_5_BpFn, sp_C_5_BmFn, sp_C_6_BpFn, sp_C_6_BmFn]; norm_num; ring
  | 9 =>
    have hsl := sum_list_laneInt (W := 80) (B := 74) (by omega) [(sliceL 80 512 256 sp_C_2_Bp_9, sliceL 80 512 256 sp_C_2_Bm_9), (sliceL 80 512 256 sp_C_3_Bp_9, sliceL 80 512 256 sp_C_3_Bm_9), (sliceL 80 512 256 sp_C_4_Bp_9, sliceL 80 512 256 sp_C_4_Bm_9), (sliceL 80 512 256 sp_C_5_Bp_9, sliceL 80 512 256 sp_C_5_Bm_9), (sliceL 80 512 256 sp_C_6_Bp_9, sliceL 80 512 256 sp_C_6_Bm_9)] (by norm_num) (fun pm hpm => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hpm
      rcases hpm with rfl | rfl | rfl | rfl | rfl
      · exact fun m => ⟨lane_sliceL_lt (fun k _ => (sp_C_2_B_bd 9 _).1) m, lane_sliceL_lt (fun k _ => (sp_C_2_B_bd 9 _).2) m⟩
      · exact fun m => ⟨lane_sliceL_lt (fun k _ => (sp_C_3_B_bd 9 _).1) m, lane_sliceL_lt (fun k _ => (sp_C_3_B_bd 9 _).2) m⟩
      · exact fun m => ⟨lane_sliceL_lt (fun k _ => (sp_C_4_B_bd 9 _).1) m, lane_sliceL_lt (fun k _ => (sp_C_4_B_bd 9 _).2) m⟩
      · exact fun m => ⟨lane_sliceL_lt (fun k _ => (sp_C_5_B_bd 9 _).1) m, lane_sliceL_lt (fun k _ => (sp_C_5_B_bd 9 _).2) m⟩
      · exact fun m => ⟨lane_sliceL_lt (fun k _ => (sp_C_6_B_bd 9 _).1) m, lane_sliceL_lt (fun k _ => (sp_C_6_B_bd 9 _).2) m⟩) t
    have heq : (laneInt 80 (zone_C_2_bs.getD 9 (0, 0)).1 (zone_C_2_bs.getD 9 (0, 0)).2 t : ℝ) = (([(sliceL 80 512 256 sp_C_2_Bp_9, sliceL 80 512 256 sp_C_2_Bm_9), (sliceL 80 512 256 sp_C_3_Bp_9, sliceL 80 512 256 sp_C_3_Bm_9), (sliceL 80 512 256 sp_C_4_Bp_9, sliceL 80 512 256 sp_C_4_Bm_9), (sliceL 80 512 256 sp_C_5_Bp_9, sliceL 80 512 256 sp_C_5_Bm_9), (sliceL 80 512 256 sp_C_6_Bp_9, sliceL 80 512 256 sp_C_6_Bm_9)].map fun pm => laneInt 80 pm.1 pm.2 t).sum : ℝ) := by change (laneInt 80 z_C_2_bp_9 z_C_2_bm_9 t : ℝ) = _; rw [z_C_2_bp_9_eq, z_C_2_bm_9_eq]; exact_mod_cast hsl
    rw [heq]; simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, Int.cast_add, laneInt_sliceL 80 512 256 _ _ t _ht, show 512 + t = j - 2048 by omega, sp_C_2_BpFn, sp_C_2_BmFn, sp_C_3_BpFn, sp_C_3_BmFn, sp_C_4_BpFn, sp_C_4_BmFn, sp_C_5_BpFn, sp_C_5_BmFn, sp_C_6_BpFn, sp_C_6_BmFn]; norm_num; ring
  | 10 =>
    have hsl := sum_list_laneInt (W := 80) (B := 74) (by omega) [(sliceL 80 512 256 sp_C_3_Bp_10, sliceL 80 512 256 sp_C_3_Bm_10), (sliceL 80 512 256 sp_C_4_Bp_10, sliceL 80 512 256 sp_C_4_Bm_10), (sliceL 80 512 256 sp_C_5_Bp_10, sliceL 80 512 256 sp_C_5_Bm_10), (sliceL 80 512 256 sp_C_6_Bp_10, sliceL 80 512 256 sp_C_6_Bm_10)] (by norm_num) (fun pm hpm => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hpm
      rcases hpm with rfl | rfl | rfl | rfl
      · exact fun m => ⟨lane_sliceL_lt (fun k _ => (sp_C_3_B_bd 10 _).1) m, lane_sliceL_lt (fun k _ => (sp_C_3_B_bd 10 _).2) m⟩
      · exact fun m => ⟨lane_sliceL_lt (fun k _ => (sp_C_4_B_bd 10 _).1) m, lane_sliceL_lt (fun k _ => (sp_C_4_B_bd 10 _).2) m⟩
      · exact fun m => ⟨lane_sliceL_lt (fun k _ => (sp_C_5_B_bd 10 _).1) m, lane_sliceL_lt (fun k _ => (sp_C_5_B_bd 10 _).2) m⟩
      · exact fun m => ⟨lane_sliceL_lt (fun k _ => (sp_C_6_B_bd 10 _).1) m, lane_sliceL_lt (fun k _ => (sp_C_6_B_bd 10 _).2) m⟩) t
    have heq : (laneInt 80 (zone_C_2_bs.getD 10 (0, 0)).1 (zone_C_2_bs.getD 10 (0, 0)).2 t : ℝ) = (([(sliceL 80 512 256 sp_C_3_Bp_10, sliceL 80 512 256 sp_C_3_Bm_10), (sliceL 80 512 256 sp_C_4_Bp_10, sliceL 80 512 256 sp_C_4_Bm_10), (sliceL 80 512 256 sp_C_5_Bp_10, sliceL 80 512 256 sp_C_5_Bm_10), (sliceL 80 512 256 sp_C_6_Bp_10, sliceL 80 512 256 sp_C_6_Bm_10)].map fun pm => laneInt 80 pm.1 pm.2 t).sum : ℝ) := by change (laneInt 80 z_C_2_bp_10 z_C_2_bm_10 t : ℝ) = _; rw [z_C_2_bp_10_eq, z_C_2_bm_10_eq]; exact_mod_cast hsl
    rw [heq]; simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, Int.cast_add, laneInt_sliceL 80 512 256 _ _ t _ht, show 512 + t = j - 2048 by omega, sp_C_3_BpFn, sp_C_3_BmFn, sp_C_4_BpFn, sp_C_4_BmFn, sp_C_5_BpFn, sp_C_5_BmFn, sp_C_6_BpFn, sp_C_6_BmFn]; norm_num; ring
  | 11 =>
    have hsl := sum_list_laneInt (W := 80) (B := 74) (by omega) [(sliceL 80 512 256 sp_C_3_Bp_11, sliceL 80 512 256 sp_C_3_Bm_11), (sliceL 80 512 256 sp_C_4_Bp_11, sliceL 80 512 256 sp_C_4_Bm_11), (sliceL 80 512 256 sp_C_5_Bp_11, sliceL 80 512 256 sp_C_5_Bm_11), (sliceL 80 512 256 sp_C_6_Bp_11, sliceL 80 512 256 sp_C_6_Bm_11)] (by norm_num) (fun pm hpm => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hpm
      rcases hpm with rfl | rfl | rfl | rfl
      · exact fun m => ⟨lane_sliceL_lt (fun k _ => (sp_C_3_B_bd 11 _).1) m, lane_sliceL_lt (fun k _ => (sp_C_3_B_bd 11 _).2) m⟩
      · exact fun m => ⟨lane_sliceL_lt (fun k _ => (sp_C_4_B_bd 11 _).1) m, lane_sliceL_lt (fun k _ => (sp_C_4_B_bd 11 _).2) m⟩
      · exact fun m => ⟨lane_sliceL_lt (fun k _ => (sp_C_5_B_bd 11 _).1) m, lane_sliceL_lt (fun k _ => (sp_C_5_B_bd 11 _).2) m⟩
      · exact fun m => ⟨lane_sliceL_lt (fun k _ => (sp_C_6_B_bd 11 _).1) m, lane_sliceL_lt (fun k _ => (sp_C_6_B_bd 11 _).2) m⟩) t
    have heq : (laneInt 80 (zone_C_2_bs.getD 11 (0, 0)).1 (zone_C_2_bs.getD 11 (0, 0)).2 t : ℝ) = (([(sliceL 80 512 256 sp_C_3_Bp_11, sliceL 80 512 256 sp_C_3_Bm_11), (sliceL 80 512 256 sp_C_4_Bp_11, sliceL 80 512 256 sp_C_4_Bm_11), (sliceL 80 512 256 sp_C_5_Bp_11, sliceL 80 512 256 sp_C_5_Bm_11), (sliceL 80 512 256 sp_C_6_Bp_11, sliceL 80 512 256 sp_C_6_Bm_11)].map fun pm => laneInt 80 pm.1 pm.2 t).sum : ℝ) := by change (laneInt 80 z_C_2_bp_11 z_C_2_bm_11 t : ℝ) = _; rw [z_C_2_bp_11_eq, z_C_2_bm_11_eq]; exact_mod_cast hsl
    rw [heq]; simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, Int.cast_add, laneInt_sliceL 80 512 256 _ _ t _ht, show 512 + t = j - 2048 by omega, sp_C_3_BpFn, sp_C_3_BmFn, sp_C_4_BpFn, sp_C_4_BmFn, sp_C_5_BpFn, sp_C_5_BmFn, sp_C_6_BpFn, sp_C_6_BmFn]; norm_num; ring
  | 12 =>
    have hsl := sum_list_laneInt (W := 80) (B := 74) (by omega) [(sliceL 80 512 256 sp_C_4_Bp_12, sliceL 80 512 256 sp_C_4_Bm_12), (sliceL 80 512 256 sp_C_5_Bp_12, sliceL 80 512 256 sp_C_5_Bm_12), (sliceL 80 512 256 sp_C_6_Bp_12, sliceL 80 512 256 sp_C_6_Bm_12)] (by norm_num) (fun pm hpm => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hpm
      rcases hpm with rfl | rfl | rfl
      · exact fun m => ⟨lane_sliceL_lt (fun k _ => (sp_C_4_B_bd 12 _).1) m, lane_sliceL_lt (fun k _ => (sp_C_4_B_bd 12 _).2) m⟩
      · exact fun m => ⟨lane_sliceL_lt (fun k _ => (sp_C_5_B_bd 12 _).1) m, lane_sliceL_lt (fun k _ => (sp_C_5_B_bd 12 _).2) m⟩
      · exact fun m => ⟨lane_sliceL_lt (fun k _ => (sp_C_6_B_bd 12 _).1) m, lane_sliceL_lt (fun k _ => (sp_C_6_B_bd 12 _).2) m⟩) t
    have heq : (laneInt 80 (zone_C_2_bs.getD 12 (0, 0)).1 (zone_C_2_bs.getD 12 (0, 0)).2 t : ℝ) = (([(sliceL 80 512 256 sp_C_4_Bp_12, sliceL 80 512 256 sp_C_4_Bm_12), (sliceL 80 512 256 sp_C_5_Bp_12, sliceL 80 512 256 sp_C_5_Bm_12), (sliceL 80 512 256 sp_C_6_Bp_12, sliceL 80 512 256 sp_C_6_Bm_12)].map fun pm => laneInt 80 pm.1 pm.2 t).sum : ℝ) := by change (laneInt 80 z_C_2_bp_12 z_C_2_bm_12 t : ℝ) = _; rw [z_C_2_bp_12_eq, z_C_2_bm_12_eq]; exact_mod_cast hsl
    rw [heq]; simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, Int.cast_add, laneInt_sliceL 80 512 256 _ _ t _ht, show 512 + t = j - 2048 by omega, sp_C_4_BpFn, sp_C_4_BmFn, sp_C_5_BpFn, sp_C_5_BmFn, sp_C_6_BpFn, sp_C_6_BmFn]; norm_num; ring
  | 13 =>
    have hsl := sum_list_laneInt (W := 80) (B := 74) (by omega) [(sliceL 80 512 256 sp_C_5_Bp_13, sliceL 80 512 256 sp_C_5_Bm_13), (sliceL 80 512 256 sp_C_6_Bp_13, sliceL 80 512 256 sp_C_6_Bm_13)] (by norm_num) (fun pm hpm => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hpm
      rcases hpm with rfl | rfl
      · exact fun m => ⟨lane_sliceL_lt (fun k _ => (sp_C_5_B_bd 13 _).1) m, lane_sliceL_lt (fun k _ => (sp_C_5_B_bd 13 _).2) m⟩
      · exact fun m => ⟨lane_sliceL_lt (fun k _ => (sp_C_6_B_bd 13 _).1) m, lane_sliceL_lt (fun k _ => (sp_C_6_B_bd 13 _).2) m⟩) t
    have heq : (laneInt 80 (zone_C_2_bs.getD 13 (0, 0)).1 (zone_C_2_bs.getD 13 (0, 0)).2 t : ℝ) = (([(sliceL 80 512 256 sp_C_5_Bp_13, sliceL 80 512 256 sp_C_5_Bm_13), (sliceL 80 512 256 sp_C_6_Bp_13, sliceL 80 512 256 sp_C_6_Bm_13)].map fun pm => laneInt 80 pm.1 pm.2 t).sum : ℝ) := by change (laneInt 80 z_C_2_bp_13 z_C_2_bm_13 t : ℝ) = _; rw [z_C_2_bp_13_eq, z_C_2_bm_13_eq]; exact_mod_cast hsl
    rw [heq]; simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, Int.cast_add, laneInt_sliceL 80 512 256 _ _ t _ht, show 512 + t = j - 2048 by omega, sp_C_5_BpFn, sp_C_5_BmFn, sp_C_6_BpFn, sp_C_6_BmFn]; norm_num
  | 14 =>
    have hsl := sum_list_laneInt (W := 80) (B := 74) (by omega) [(sliceL 80 512 256 sp_C_5_Bp_14, sliceL 80 512 256 sp_C_5_Bm_14), (sliceL 80 512 256 sp_C_6_Bp_14, sliceL 80 512 256 sp_C_6_Bm_14)] (by norm_num) (fun pm hpm => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hpm
      rcases hpm with rfl | rfl
      · exact fun m => ⟨lane_sliceL_lt (fun k _ => (sp_C_5_B_bd 14 _).1) m, lane_sliceL_lt (fun k _ => (sp_C_5_B_bd 14 _).2) m⟩
      · exact fun m => ⟨lane_sliceL_lt (fun k _ => (sp_C_6_B_bd 14 _).1) m, lane_sliceL_lt (fun k _ => (sp_C_6_B_bd 14 _).2) m⟩) t
    have heq : (laneInt 80 (zone_C_2_bs.getD 14 (0, 0)).1 (zone_C_2_bs.getD 14 (0, 0)).2 t : ℝ) = (([(sliceL 80 512 256 sp_C_5_Bp_14, sliceL 80 512 256 sp_C_5_Bm_14), (sliceL 80 512 256 sp_C_6_Bp_14, sliceL 80 512 256 sp_C_6_Bm_14)].map fun pm => laneInt 80 pm.1 pm.2 t).sum : ℝ) := by change (laneInt 80 z_C_2_bp_14 z_C_2_bm_14 t : ℝ) = _; rw [z_C_2_bp_14_eq, z_C_2_bm_14_eq]; exact_mod_cast hsl
    rw [heq]; simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, Int.cast_add, laneInt_sliceL 80 512 256 _ _ t _ht, show 512 + t = j - 2048 by omega, sp_C_5_BpFn, sp_C_5_BmFn, sp_C_6_BpFn, sp_C_6_BmFn]; norm_num
  | _ + 15 => omega

lemma shard_C_2 : ∀ y : ℝ, (2 * (2560 : ℝ) - 1) / (2 * 32) ≤ y → y ≤ (2 * (2816 : ℝ) - 1) / (2 * 32) → 0 < gsum allTriples y := by
  refine grid_cover_pos (Q := 32) (j0 := 2560) (j1 := 2816) (by omega) (by omega) fun j hj1 hj2 u hu => ?_
  set t := j - 2560 with ht_def
  have ht : t < 256 := by omega
  push_cast
  set y := (j : ℝ) / 32 + u / (2 * 32) with hy_def
  have hy_ge : (2 * (2560 : ℝ) - 1) / (2 * 32) ≤ y := by (have hjR : (2560 : ℝ) ≤ j := by exact_mod_cast hj1); rw [abs_le] at hu; dsimp [y]; linarith only [hjR, hu.1]
  have hck := checkZoneShard_sound 80 3378939767262509113522690978740 8 256 zone_C_2_bs _ zone_C_2_fs zone_C_2_ok t ht hu
  have hsum_sp := shard_C_2_sp hj1 ht ht_def
  have hlen_bs : zone_C_2_bs.length = 14 + 1 := rfl
  push_cast at hck
  simp only [hlen_bs, List.map_map, Function.comp_def, Int.cast_sum, Int.cast_mul, apply_ite Int.cast, Int.cast_zero, show (18446744073709551616 : ℝ) = 2 ^ 64 by norm_num] at hck
  rw [zone_poly_split 14 (fun i => (laneInt 80 (zone_C_2_bs.getD i (0, 0)).1 (zone_C_2_bs.getD i (0, 0)).2 t : ℝ)) _ zone_C_2_fs t u] at hck
  have hsp_rew : ∑ i ∈ range (14 + 1), (laneInt 80 (zone_C_2_bs.getD i (0, 0)).1 (zone_C_2_bs.getD i (0, 0)).2 t : ℝ) / 2 ^ 64 * u ^ i = (∑ p ∈ range (8 + 1), (laneInt 80 (sp_C_1_BpFn p) (sp_C_1_BmFn p) (j - 2048) : ℝ) / 2 ^ 64 * u ^ p) + (∑ p ∈ range (9 + 1), (laneInt 80 (sp_C_2_BpFn p) (sp_C_2_BmFn p) (j - 2048) : ℝ) / 2 ^ 64 * u ^ p) + (∑ p ∈ range (11 + 1), (laneInt 80 (sp_C_3_BpFn p) (sp_C_3_BmFn p) (j - 2048) : ℝ) / 2 ^ 64 * u ^ p) + (∑ p ∈ range (12 + 1), (laneInt 80 (sp_C_4_BpFn p) (sp_C_4_BmFn p) (j - 2048) : ℝ) / 2 ^ 64 * u ^ p) + (∑ p ∈ range (14 + 1), (laneInt 80 (sp_C_5_BpFn p) (sp_C_5_BmFn p) (j - 2048) : ℝ) / 2 ^ 64 * u ^ p) + (∑ p ∈ range (14 + 1), (laneInt 80 (sp_C_6_BpFn p) (sp_C_6_BmFn p) (j - 2048) : ℝ) / 2 ^ 64 * u ^ p) := by
    have h1 : ∀ i ∈ range (14 + 1), (laneInt 80 (zone_C_2_bs.getD i (0, 0)).1 (zone_C_2_bs.getD i (0, 0)).2 t : ℝ) / 2 ^ 64 * u ^ i = (if i < 9 then (laneInt 80 (sp_C_1_BpFn i) (sp_C_1_BmFn i) (j - 2048) : ℝ) / 2 ^ 64 * u ^ i else 0) + (if i < 10 then (laneInt 80 (sp_C_2_BpFn i) (sp_C_2_BmFn i) (j - 2048) : ℝ) / 2 ^ 64 * u ^ i else 0) + (if i < 12 then (laneInt 80 (sp_C_3_BpFn i) (sp_C_3_BmFn i) (j - 2048) : ℝ) / 2 ^ 64 * u ^ i else 0) + (if i < 13 then (laneInt 80 (sp_C_4_BpFn i) (sp_C_4_BmFn i) (j - 2048) : ℝ) / 2 ^ 64 * u ^ i else 0) + (if i < 15 then (laneInt 80 (sp_C_5_BpFn i) (sp_C_5_BmFn i) (j - 2048) : ℝ) / 2 ^ 64 * u ^ i else 0) + (if i < 15 then (laneInt 80 (sp_C_6_BpFn i) (sp_C_6_BmFn i) (j - 2048) : ℝ) / 2 ^ 64 * u ^ i else 0) := fun i hi => by rw [hsum_sp i (Finset.mem_range.mp hi)]; simp only [add_div, add_mul, ite_div, zero_div, ite_mul, zero_mul]
    rw [Finset.sum_congr rfl h1]; simp only [Finset.sum_add_distrib]
    rw [sum_range_ite_lt_C (14 + 1) (8 + 1) _ (by omega), sum_range_ite_lt_C (14 + 1) (9 + 1) _ (by omega), sum_range_ite_lt_C (14 + 1) (11 + 1) _ (by omega), sum_range_ite_lt_C (14 + 1) (12 + 1) _ (by omega), sum_range_ite_lt_C (14 + 1) (14 + 1) _ (by omega), sum_range_ite_lt_C (14 + 1) (14 + 1) _ (by omega)]
  have hg_eq := allTriples_eq_C y
  have hcTf := cT_ft_abs_le (y := y) (by linarith only [hy_ge])
  have htf_l : (0 : ℝ) ≤ ((1082747501 : ℝ) / 140737488355328) * gb (1 / 1024) 220 y := mul_nonneg (by norm_num) (by unfold gb; positivity)
  have hsp0 := sp_om_C_0 (y := y) (by linarith only [hy_ge])
  have hft0 := ft_om_C_0 (y := y) (by linarith only [hy_ge])
  have hsp1 := sp_C_1_sound (j := j) (by omega) (by omega) hu; rw [← hy_def] at hsp1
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
  simp only [zone_C_2_fs, List.map_nil, List.sum_nil, add_zero] at hck
  rw [hsp_rew] at hck
  simp only [lane_zero, Nat.cast_zero, zero_div, add_zero] at hck
  linarith only [hck, hg_eq, htf_l, (abs_le.mp hcTf).1, (abs_le.mp hsp0).1, (abs_le.mp hft0).1, (abs_le.mp hsp1).1, (abs_le.mp hft1).1, (abs_le.mp hsp2).1, (abs_le.mp hft2).1, (abs_le.mp hsp3).1, (abs_le.mp hft3).1, (abs_le.mp hsp4).1, (abs_le.mp hft4).1, (abs_le.mp hsp5).1, (abs_le.mp hft5).1, (abs_le.mp hsp6).1, (abs_le.mp hft6).1, (abs_le.mp hsp7).1, (abs_le.mp hft7).1, (abs_le.mp hsp8).1, (abs_le.mp hft8).1, (abs_le.mp hsp9).1, (abs_le.mp hft9).1, (abs_le.mp hsp10).1, (abs_le.mp hft10).1, (abs_le.mp hsp11).1, (abs_le.mp hft11).1]

private lemma shard_C_3_sp {j t : ℕ} (_hj1 : 2816 ≤ j) (_ht : t < 256) (_ht_eq : t = j - 2816) :
    ∀ i < 15, (laneInt 80 (zone_C_3_bs.getD i (0, 0)).1 (zone_C_3_bs.getD i (0, 0)).2 t : ℝ) = (if i < 10 then (laneInt 80 (sp_C_2_BpFn i) (sp_C_2_BmFn i) (j - 2048) : ℝ) else 0) + (if i < 12 then (laneInt 80 (sp_C_3_BpFn i) (sp_C_3_BmFn i) (j - 2048) : ℝ) else 0) + (if i < 13 then (laneInt 80 (sp_C_4_BpFn i) (sp_C_4_BmFn i) (j - 2048) : ℝ) else 0) + (if i < 15 then (laneInt 80 (sp_C_5_BpFn i) (sp_C_5_BmFn i) (j - 2048) : ℝ) else 0) + (if i < 15 then (laneInt 80 (sp_C_6_BpFn i) (sp_C_6_BmFn i) (j - 2048) : ℝ) else 0) := by
  intro i hi; match i with
  | 0 =>
    have hsl := sum_list_laneInt (W := 80) (B := 74) (by omega) [(sliceL 80 768 256 sp_C_2_Bp_0, sliceL 80 768 256 sp_C_2_Bm_0), (sliceL 80 768 256 sp_C_3_Bp_0, sliceL 80 768 256 sp_C_3_Bm_0), (sliceL 80 768 256 sp_C_4_Bp_0, sliceL 80 768 256 sp_C_4_Bm_0), (sliceL 80 768 256 sp_C_5_Bp_0, sliceL 80 768 256 sp_C_5_Bm_0), (sliceL 80 768 256 sp_C_6_Bp_0, sliceL 80 768 256 sp_C_6_Bm_0)] (by norm_num) (fun pm hpm => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hpm
      rcases hpm with rfl | rfl | rfl | rfl | rfl
      · exact fun m => ⟨lane_sliceL_lt (fun k _ => (sp_C_2_B_bd 0 _).1) m, lane_sliceL_lt (fun k _ => (sp_C_2_B_bd 0 _).2) m⟩
      · exact fun m => ⟨lane_sliceL_lt (fun k _ => (sp_C_3_B_bd 0 _).1) m, lane_sliceL_lt (fun k _ => (sp_C_3_B_bd 0 _).2) m⟩
      · exact fun m => ⟨lane_sliceL_lt (fun k _ => (sp_C_4_B_bd 0 _).1) m, lane_sliceL_lt (fun k _ => (sp_C_4_B_bd 0 _).2) m⟩
      · exact fun m => ⟨lane_sliceL_lt (fun k _ => (sp_C_5_B_bd 0 _).1) m, lane_sliceL_lt (fun k _ => (sp_C_5_B_bd 0 _).2) m⟩
      · exact fun m => ⟨lane_sliceL_lt (fun k _ => (sp_C_6_B_bd 0 _).1) m, lane_sliceL_lt (fun k _ => (sp_C_6_B_bd 0 _).2) m⟩) t
    have heq : (laneInt 80 (zone_C_3_bs.getD 0 (0, 0)).1 (zone_C_3_bs.getD 0 (0, 0)).2 t : ℝ) = (([(sliceL 80 768 256 sp_C_2_Bp_0, sliceL 80 768 256 sp_C_2_Bm_0), (sliceL 80 768 256 sp_C_3_Bp_0, sliceL 80 768 256 sp_C_3_Bm_0), (sliceL 80 768 256 sp_C_4_Bp_0, sliceL 80 768 256 sp_C_4_Bm_0), (sliceL 80 768 256 sp_C_5_Bp_0, sliceL 80 768 256 sp_C_5_Bm_0), (sliceL 80 768 256 sp_C_6_Bp_0, sliceL 80 768 256 sp_C_6_Bm_0)].map fun pm => laneInt 80 pm.1 pm.2 t).sum : ℝ) := by change (laneInt 80 z_C_3_bp_0 z_C_3_bm_0 t : ℝ) = _; rw [z_C_3_bp_0_eq, z_C_3_bm_0_eq]; exact_mod_cast hsl
    rw [heq]; simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, Int.cast_add, laneInt_sliceL 80 768 256 _ _ t _ht, show 768 + t = j - 2048 by omega, sp_C_2_BpFn, sp_C_2_BmFn, sp_C_3_BpFn, sp_C_3_BmFn, sp_C_4_BpFn, sp_C_4_BmFn, sp_C_5_BpFn, sp_C_5_BmFn, sp_C_6_BpFn, sp_C_6_BmFn]; norm_num; ring
  | 1 =>
    have hsl := sum_list_laneInt (W := 80) (B := 74) (by omega) [(sliceL 80 768 256 sp_C_2_Bp_1, sliceL 80 768 256 sp_C_2_Bm_1), (sliceL 80 768 256 sp_C_3_Bp_1, sliceL 80 768 256 sp_C_3_Bm_1), (sliceL 80 768 256 sp_C_4_Bp_1, sliceL 80 768 256 sp_C_4_Bm_1), (sliceL 80 768 256 sp_C_5_Bp_1, sliceL 80 768 256 sp_C_5_Bm_1), (sliceL 80 768 256 sp_C_6_Bp_1, sliceL 80 768 256 sp_C_6_Bm_1)] (by norm_num) (fun pm hpm => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hpm
      rcases hpm with rfl | rfl | rfl | rfl | rfl
      · exact fun m => ⟨lane_sliceL_lt (fun k _ => (sp_C_2_B_bd 1 _).1) m, lane_sliceL_lt (fun k _ => (sp_C_2_B_bd 1 _).2) m⟩
      · exact fun m => ⟨lane_sliceL_lt (fun k _ => (sp_C_3_B_bd 1 _).1) m, lane_sliceL_lt (fun k _ => (sp_C_3_B_bd 1 _).2) m⟩
      · exact fun m => ⟨lane_sliceL_lt (fun k _ => (sp_C_4_B_bd 1 _).1) m, lane_sliceL_lt (fun k _ => (sp_C_4_B_bd 1 _).2) m⟩
      · exact fun m => ⟨lane_sliceL_lt (fun k _ => (sp_C_5_B_bd 1 _).1) m, lane_sliceL_lt (fun k _ => (sp_C_5_B_bd 1 _).2) m⟩
      · exact fun m => ⟨lane_sliceL_lt (fun k _ => (sp_C_6_B_bd 1 _).1) m, lane_sliceL_lt (fun k _ => (sp_C_6_B_bd 1 _).2) m⟩) t
    have heq : (laneInt 80 (zone_C_3_bs.getD 1 (0, 0)).1 (zone_C_3_bs.getD 1 (0, 0)).2 t : ℝ) = (([(sliceL 80 768 256 sp_C_2_Bp_1, sliceL 80 768 256 sp_C_2_Bm_1), (sliceL 80 768 256 sp_C_3_Bp_1, sliceL 80 768 256 sp_C_3_Bm_1), (sliceL 80 768 256 sp_C_4_Bp_1, sliceL 80 768 256 sp_C_4_Bm_1), (sliceL 80 768 256 sp_C_5_Bp_1, sliceL 80 768 256 sp_C_5_Bm_1), (sliceL 80 768 256 sp_C_6_Bp_1, sliceL 80 768 256 sp_C_6_Bm_1)].map fun pm => laneInt 80 pm.1 pm.2 t).sum : ℝ) := by change (laneInt 80 z_C_3_bp_1 z_C_3_bm_1 t : ℝ) = _; rw [z_C_3_bp_1_eq, z_C_3_bm_1_eq]; exact_mod_cast hsl
    rw [heq]; simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, Int.cast_add, laneInt_sliceL 80 768 256 _ _ t _ht, show 768 + t = j - 2048 by omega, sp_C_2_BpFn, sp_C_2_BmFn, sp_C_3_BpFn, sp_C_3_BmFn, sp_C_4_BpFn, sp_C_4_BmFn, sp_C_5_BpFn, sp_C_5_BmFn, sp_C_6_BpFn, sp_C_6_BmFn]; norm_num; ring
  | 2 =>
    have hsl := sum_list_laneInt (W := 80) (B := 74) (by omega) [(sliceL 80 768 256 sp_C_2_Bp_2, sliceL 80 768 256 sp_C_2_Bm_2), (sliceL 80 768 256 sp_C_3_Bp_2, sliceL 80 768 256 sp_C_3_Bm_2), (sliceL 80 768 256 sp_C_4_Bp_2, sliceL 80 768 256 sp_C_4_Bm_2), (sliceL 80 768 256 sp_C_5_Bp_2, sliceL 80 768 256 sp_C_5_Bm_2), (sliceL 80 768 256 sp_C_6_Bp_2, sliceL 80 768 256 sp_C_6_Bm_2)] (by norm_num) (fun pm hpm => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hpm
      rcases hpm with rfl | rfl | rfl | rfl | rfl
      · exact fun m => ⟨lane_sliceL_lt (fun k _ => (sp_C_2_B_bd 2 _).1) m, lane_sliceL_lt (fun k _ => (sp_C_2_B_bd 2 _).2) m⟩
      · exact fun m => ⟨lane_sliceL_lt (fun k _ => (sp_C_3_B_bd 2 _).1) m, lane_sliceL_lt (fun k _ => (sp_C_3_B_bd 2 _).2) m⟩
      · exact fun m => ⟨lane_sliceL_lt (fun k _ => (sp_C_4_B_bd 2 _).1) m, lane_sliceL_lt (fun k _ => (sp_C_4_B_bd 2 _).2) m⟩
      · exact fun m => ⟨lane_sliceL_lt (fun k _ => (sp_C_5_B_bd 2 _).1) m, lane_sliceL_lt (fun k _ => (sp_C_5_B_bd 2 _).2) m⟩
      · exact fun m => ⟨lane_sliceL_lt (fun k _ => (sp_C_6_B_bd 2 _).1) m, lane_sliceL_lt (fun k _ => (sp_C_6_B_bd 2 _).2) m⟩) t
    have heq : (laneInt 80 (zone_C_3_bs.getD 2 (0, 0)).1 (zone_C_3_bs.getD 2 (0, 0)).2 t : ℝ) = (([(sliceL 80 768 256 sp_C_2_Bp_2, sliceL 80 768 256 sp_C_2_Bm_2), (sliceL 80 768 256 sp_C_3_Bp_2, sliceL 80 768 256 sp_C_3_Bm_2), (sliceL 80 768 256 sp_C_4_Bp_2, sliceL 80 768 256 sp_C_4_Bm_2), (sliceL 80 768 256 sp_C_5_Bp_2, sliceL 80 768 256 sp_C_5_Bm_2), (sliceL 80 768 256 sp_C_6_Bp_2, sliceL 80 768 256 sp_C_6_Bm_2)].map fun pm => laneInt 80 pm.1 pm.2 t).sum : ℝ) := by change (laneInt 80 z_C_3_bp_2 z_C_3_bm_2 t : ℝ) = _; rw [z_C_3_bp_2_eq, z_C_3_bm_2_eq]; exact_mod_cast hsl
    rw [heq]; simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, Int.cast_add, laneInt_sliceL 80 768 256 _ _ t _ht, show 768 + t = j - 2048 by omega, sp_C_2_BpFn, sp_C_2_BmFn, sp_C_3_BpFn, sp_C_3_BmFn, sp_C_4_BpFn, sp_C_4_BmFn, sp_C_5_BpFn, sp_C_5_BmFn, sp_C_6_BpFn, sp_C_6_BmFn]; norm_num; ring
  | 3 =>
    have hsl := sum_list_laneInt (W := 80) (B := 74) (by omega) [(sliceL 80 768 256 sp_C_2_Bp_3, sliceL 80 768 256 sp_C_2_Bm_3), (sliceL 80 768 256 sp_C_3_Bp_3, sliceL 80 768 256 sp_C_3_Bm_3), (sliceL 80 768 256 sp_C_4_Bp_3, sliceL 80 768 256 sp_C_4_Bm_3), (sliceL 80 768 256 sp_C_5_Bp_3, sliceL 80 768 256 sp_C_5_Bm_3), (sliceL 80 768 256 sp_C_6_Bp_3, sliceL 80 768 256 sp_C_6_Bm_3)] (by norm_num) (fun pm hpm => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hpm
      rcases hpm with rfl | rfl | rfl | rfl | rfl
      · exact fun m => ⟨lane_sliceL_lt (fun k _ => (sp_C_2_B_bd 3 _).1) m, lane_sliceL_lt (fun k _ => (sp_C_2_B_bd 3 _).2) m⟩
      · exact fun m => ⟨lane_sliceL_lt (fun k _ => (sp_C_3_B_bd 3 _).1) m, lane_sliceL_lt (fun k _ => (sp_C_3_B_bd 3 _).2) m⟩
      · exact fun m => ⟨lane_sliceL_lt (fun k _ => (sp_C_4_B_bd 3 _).1) m, lane_sliceL_lt (fun k _ => (sp_C_4_B_bd 3 _).2) m⟩
      · exact fun m => ⟨lane_sliceL_lt (fun k _ => (sp_C_5_B_bd 3 _).1) m, lane_sliceL_lt (fun k _ => (sp_C_5_B_bd 3 _).2) m⟩
      · exact fun m => ⟨lane_sliceL_lt (fun k _ => (sp_C_6_B_bd 3 _).1) m, lane_sliceL_lt (fun k _ => (sp_C_6_B_bd 3 _).2) m⟩) t
    have heq : (laneInt 80 (zone_C_3_bs.getD 3 (0, 0)).1 (zone_C_3_bs.getD 3 (0, 0)).2 t : ℝ) = (([(sliceL 80 768 256 sp_C_2_Bp_3, sliceL 80 768 256 sp_C_2_Bm_3), (sliceL 80 768 256 sp_C_3_Bp_3, sliceL 80 768 256 sp_C_3_Bm_3), (sliceL 80 768 256 sp_C_4_Bp_3, sliceL 80 768 256 sp_C_4_Bm_3), (sliceL 80 768 256 sp_C_5_Bp_3, sliceL 80 768 256 sp_C_5_Bm_3), (sliceL 80 768 256 sp_C_6_Bp_3, sliceL 80 768 256 sp_C_6_Bm_3)].map fun pm => laneInt 80 pm.1 pm.2 t).sum : ℝ) := by change (laneInt 80 z_C_3_bp_3 z_C_3_bm_3 t : ℝ) = _; rw [z_C_3_bp_3_eq, z_C_3_bm_3_eq]; exact_mod_cast hsl
    rw [heq]; simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, Int.cast_add, laneInt_sliceL 80 768 256 _ _ t _ht, show 768 + t = j - 2048 by omega, sp_C_2_BpFn, sp_C_2_BmFn, sp_C_3_BpFn, sp_C_3_BmFn, sp_C_4_BpFn, sp_C_4_BmFn, sp_C_5_BpFn, sp_C_5_BmFn, sp_C_6_BpFn, sp_C_6_BmFn]; norm_num; ring
  | 4 =>
    have hsl := sum_list_laneInt (W := 80) (B := 74) (by omega) [(sliceL 80 768 256 sp_C_2_Bp_4, sliceL 80 768 256 sp_C_2_Bm_4), (sliceL 80 768 256 sp_C_3_Bp_4, sliceL 80 768 256 sp_C_3_Bm_4), (sliceL 80 768 256 sp_C_4_Bp_4, sliceL 80 768 256 sp_C_4_Bm_4), (sliceL 80 768 256 sp_C_5_Bp_4, sliceL 80 768 256 sp_C_5_Bm_4), (sliceL 80 768 256 sp_C_6_Bp_4, sliceL 80 768 256 sp_C_6_Bm_4)] (by norm_num) (fun pm hpm => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hpm
      rcases hpm with rfl | rfl | rfl | rfl | rfl
      · exact fun m => ⟨lane_sliceL_lt (fun k _ => (sp_C_2_B_bd 4 _).1) m, lane_sliceL_lt (fun k _ => (sp_C_2_B_bd 4 _).2) m⟩
      · exact fun m => ⟨lane_sliceL_lt (fun k _ => (sp_C_3_B_bd 4 _).1) m, lane_sliceL_lt (fun k _ => (sp_C_3_B_bd 4 _).2) m⟩
      · exact fun m => ⟨lane_sliceL_lt (fun k _ => (sp_C_4_B_bd 4 _).1) m, lane_sliceL_lt (fun k _ => (sp_C_4_B_bd 4 _).2) m⟩
      · exact fun m => ⟨lane_sliceL_lt (fun k _ => (sp_C_5_B_bd 4 _).1) m, lane_sliceL_lt (fun k _ => (sp_C_5_B_bd 4 _).2) m⟩
      · exact fun m => ⟨lane_sliceL_lt (fun k _ => (sp_C_6_B_bd 4 _).1) m, lane_sliceL_lt (fun k _ => (sp_C_6_B_bd 4 _).2) m⟩) t
    have heq : (laneInt 80 (zone_C_3_bs.getD 4 (0, 0)).1 (zone_C_3_bs.getD 4 (0, 0)).2 t : ℝ) = (([(sliceL 80 768 256 sp_C_2_Bp_4, sliceL 80 768 256 sp_C_2_Bm_4), (sliceL 80 768 256 sp_C_3_Bp_4, sliceL 80 768 256 sp_C_3_Bm_4), (sliceL 80 768 256 sp_C_4_Bp_4, sliceL 80 768 256 sp_C_4_Bm_4), (sliceL 80 768 256 sp_C_5_Bp_4, sliceL 80 768 256 sp_C_5_Bm_4), (sliceL 80 768 256 sp_C_6_Bp_4, sliceL 80 768 256 sp_C_6_Bm_4)].map fun pm => laneInt 80 pm.1 pm.2 t).sum : ℝ) := by change (laneInt 80 z_C_3_bp_4 z_C_3_bm_4 t : ℝ) = _; rw [z_C_3_bp_4_eq, z_C_3_bm_4_eq]; exact_mod_cast hsl
    rw [heq]; simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, Int.cast_add, laneInt_sliceL 80 768 256 _ _ t _ht, show 768 + t = j - 2048 by omega, sp_C_2_BpFn, sp_C_2_BmFn, sp_C_3_BpFn, sp_C_3_BmFn, sp_C_4_BpFn, sp_C_4_BmFn, sp_C_5_BpFn, sp_C_5_BmFn, sp_C_6_BpFn, sp_C_6_BmFn]; norm_num; ring
  | 5 =>
    have hsl := sum_list_laneInt (W := 80) (B := 74) (by omega) [(sliceL 80 768 256 sp_C_2_Bp_5, sliceL 80 768 256 sp_C_2_Bm_5), (sliceL 80 768 256 sp_C_3_Bp_5, sliceL 80 768 256 sp_C_3_Bm_5), (sliceL 80 768 256 sp_C_4_Bp_5, sliceL 80 768 256 sp_C_4_Bm_5), (sliceL 80 768 256 sp_C_5_Bp_5, sliceL 80 768 256 sp_C_5_Bm_5), (sliceL 80 768 256 sp_C_6_Bp_5, sliceL 80 768 256 sp_C_6_Bm_5)] (by norm_num) (fun pm hpm => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hpm
      rcases hpm with rfl | rfl | rfl | rfl | rfl
      · exact fun m => ⟨lane_sliceL_lt (fun k _ => (sp_C_2_B_bd 5 _).1) m, lane_sliceL_lt (fun k _ => (sp_C_2_B_bd 5 _).2) m⟩
      · exact fun m => ⟨lane_sliceL_lt (fun k _ => (sp_C_3_B_bd 5 _).1) m, lane_sliceL_lt (fun k _ => (sp_C_3_B_bd 5 _).2) m⟩
      · exact fun m => ⟨lane_sliceL_lt (fun k _ => (sp_C_4_B_bd 5 _).1) m, lane_sliceL_lt (fun k _ => (sp_C_4_B_bd 5 _).2) m⟩
      · exact fun m => ⟨lane_sliceL_lt (fun k _ => (sp_C_5_B_bd 5 _).1) m, lane_sliceL_lt (fun k _ => (sp_C_5_B_bd 5 _).2) m⟩
      · exact fun m => ⟨lane_sliceL_lt (fun k _ => (sp_C_6_B_bd 5 _).1) m, lane_sliceL_lt (fun k _ => (sp_C_6_B_bd 5 _).2) m⟩) t
    have heq : (laneInt 80 (zone_C_3_bs.getD 5 (0, 0)).1 (zone_C_3_bs.getD 5 (0, 0)).2 t : ℝ) = (([(sliceL 80 768 256 sp_C_2_Bp_5, sliceL 80 768 256 sp_C_2_Bm_5), (sliceL 80 768 256 sp_C_3_Bp_5, sliceL 80 768 256 sp_C_3_Bm_5), (sliceL 80 768 256 sp_C_4_Bp_5, sliceL 80 768 256 sp_C_4_Bm_5), (sliceL 80 768 256 sp_C_5_Bp_5, sliceL 80 768 256 sp_C_5_Bm_5), (sliceL 80 768 256 sp_C_6_Bp_5, sliceL 80 768 256 sp_C_6_Bm_5)].map fun pm => laneInt 80 pm.1 pm.2 t).sum : ℝ) := by change (laneInt 80 z_C_3_bp_5 z_C_3_bm_5 t : ℝ) = _; rw [z_C_3_bp_5_eq, z_C_3_bm_5_eq]; exact_mod_cast hsl
    rw [heq]; simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, Int.cast_add, laneInt_sliceL 80 768 256 _ _ t _ht, show 768 + t = j - 2048 by omega, sp_C_2_BpFn, sp_C_2_BmFn, sp_C_3_BpFn, sp_C_3_BmFn, sp_C_4_BpFn, sp_C_4_BmFn, sp_C_5_BpFn, sp_C_5_BmFn, sp_C_6_BpFn, sp_C_6_BmFn]; norm_num; ring
  | 6 =>
    have hsl := sum_list_laneInt (W := 80) (B := 74) (by omega) [(sliceL 80 768 256 sp_C_2_Bp_6, sliceL 80 768 256 sp_C_2_Bm_6), (sliceL 80 768 256 sp_C_3_Bp_6, sliceL 80 768 256 sp_C_3_Bm_6), (sliceL 80 768 256 sp_C_4_Bp_6, sliceL 80 768 256 sp_C_4_Bm_6), (sliceL 80 768 256 sp_C_5_Bp_6, sliceL 80 768 256 sp_C_5_Bm_6), (sliceL 80 768 256 sp_C_6_Bp_6, sliceL 80 768 256 sp_C_6_Bm_6)] (by norm_num) (fun pm hpm => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hpm
      rcases hpm with rfl | rfl | rfl | rfl | rfl
      · exact fun m => ⟨lane_sliceL_lt (fun k _ => (sp_C_2_B_bd 6 _).1) m, lane_sliceL_lt (fun k _ => (sp_C_2_B_bd 6 _).2) m⟩
      · exact fun m => ⟨lane_sliceL_lt (fun k _ => (sp_C_3_B_bd 6 _).1) m, lane_sliceL_lt (fun k _ => (sp_C_3_B_bd 6 _).2) m⟩
      · exact fun m => ⟨lane_sliceL_lt (fun k _ => (sp_C_4_B_bd 6 _).1) m, lane_sliceL_lt (fun k _ => (sp_C_4_B_bd 6 _).2) m⟩
      · exact fun m => ⟨lane_sliceL_lt (fun k _ => (sp_C_5_B_bd 6 _).1) m, lane_sliceL_lt (fun k _ => (sp_C_5_B_bd 6 _).2) m⟩
      · exact fun m => ⟨lane_sliceL_lt (fun k _ => (sp_C_6_B_bd 6 _).1) m, lane_sliceL_lt (fun k _ => (sp_C_6_B_bd 6 _).2) m⟩) t
    have heq : (laneInt 80 (zone_C_3_bs.getD 6 (0, 0)).1 (zone_C_3_bs.getD 6 (0, 0)).2 t : ℝ) = (([(sliceL 80 768 256 sp_C_2_Bp_6, sliceL 80 768 256 sp_C_2_Bm_6), (sliceL 80 768 256 sp_C_3_Bp_6, sliceL 80 768 256 sp_C_3_Bm_6), (sliceL 80 768 256 sp_C_4_Bp_6, sliceL 80 768 256 sp_C_4_Bm_6), (sliceL 80 768 256 sp_C_5_Bp_6, sliceL 80 768 256 sp_C_5_Bm_6), (sliceL 80 768 256 sp_C_6_Bp_6, sliceL 80 768 256 sp_C_6_Bm_6)].map fun pm => laneInt 80 pm.1 pm.2 t).sum : ℝ) := by change (laneInt 80 z_C_3_bp_6 z_C_3_bm_6 t : ℝ) = _; rw [z_C_3_bp_6_eq, z_C_3_bm_6_eq]; exact_mod_cast hsl
    rw [heq]; simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, Int.cast_add, laneInt_sliceL 80 768 256 _ _ t _ht, show 768 + t = j - 2048 by omega, sp_C_2_BpFn, sp_C_2_BmFn, sp_C_3_BpFn, sp_C_3_BmFn, sp_C_4_BpFn, sp_C_4_BmFn, sp_C_5_BpFn, sp_C_5_BmFn, sp_C_6_BpFn, sp_C_6_BmFn]; norm_num; ring
  | 7 =>
    have hsl := sum_list_laneInt (W := 80) (B := 74) (by omega) [(sliceL 80 768 256 sp_C_2_Bp_7, sliceL 80 768 256 sp_C_2_Bm_7), (sliceL 80 768 256 sp_C_3_Bp_7, sliceL 80 768 256 sp_C_3_Bm_7), (sliceL 80 768 256 sp_C_4_Bp_7, sliceL 80 768 256 sp_C_4_Bm_7), (sliceL 80 768 256 sp_C_5_Bp_7, sliceL 80 768 256 sp_C_5_Bm_7), (sliceL 80 768 256 sp_C_6_Bp_7, sliceL 80 768 256 sp_C_6_Bm_7)] (by norm_num) (fun pm hpm => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hpm
      rcases hpm with rfl | rfl | rfl | rfl | rfl
      · exact fun m => ⟨lane_sliceL_lt (fun k _ => (sp_C_2_B_bd 7 _).1) m, lane_sliceL_lt (fun k _ => (sp_C_2_B_bd 7 _).2) m⟩
      · exact fun m => ⟨lane_sliceL_lt (fun k _ => (sp_C_3_B_bd 7 _).1) m, lane_sliceL_lt (fun k _ => (sp_C_3_B_bd 7 _).2) m⟩
      · exact fun m => ⟨lane_sliceL_lt (fun k _ => (sp_C_4_B_bd 7 _).1) m, lane_sliceL_lt (fun k _ => (sp_C_4_B_bd 7 _).2) m⟩
      · exact fun m => ⟨lane_sliceL_lt (fun k _ => (sp_C_5_B_bd 7 _).1) m, lane_sliceL_lt (fun k _ => (sp_C_5_B_bd 7 _).2) m⟩
      · exact fun m => ⟨lane_sliceL_lt (fun k _ => (sp_C_6_B_bd 7 _).1) m, lane_sliceL_lt (fun k _ => (sp_C_6_B_bd 7 _).2) m⟩) t
    have heq : (laneInt 80 (zone_C_3_bs.getD 7 (0, 0)).1 (zone_C_3_bs.getD 7 (0, 0)).2 t : ℝ) = (([(sliceL 80 768 256 sp_C_2_Bp_7, sliceL 80 768 256 sp_C_2_Bm_7), (sliceL 80 768 256 sp_C_3_Bp_7, sliceL 80 768 256 sp_C_3_Bm_7), (sliceL 80 768 256 sp_C_4_Bp_7, sliceL 80 768 256 sp_C_4_Bm_7), (sliceL 80 768 256 sp_C_5_Bp_7, sliceL 80 768 256 sp_C_5_Bm_7), (sliceL 80 768 256 sp_C_6_Bp_7, sliceL 80 768 256 sp_C_6_Bm_7)].map fun pm => laneInt 80 pm.1 pm.2 t).sum : ℝ) := by change (laneInt 80 z_C_3_bp_7 z_C_3_bm_7 t : ℝ) = _; rw [z_C_3_bp_7_eq, z_C_3_bm_7_eq]; exact_mod_cast hsl
    rw [heq]; simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, Int.cast_add, laneInt_sliceL 80 768 256 _ _ t _ht, show 768 + t = j - 2048 by omega, sp_C_2_BpFn, sp_C_2_BmFn, sp_C_3_BpFn, sp_C_3_BmFn, sp_C_4_BpFn, sp_C_4_BmFn, sp_C_5_BpFn, sp_C_5_BmFn, sp_C_6_BpFn, sp_C_6_BmFn]; norm_num; ring
  | 8 =>
    have hsl := sum_list_laneInt (W := 80) (B := 74) (by omega) [(sliceL 80 768 256 sp_C_2_Bp_8, sliceL 80 768 256 sp_C_2_Bm_8), (sliceL 80 768 256 sp_C_3_Bp_8, sliceL 80 768 256 sp_C_3_Bm_8), (sliceL 80 768 256 sp_C_4_Bp_8, sliceL 80 768 256 sp_C_4_Bm_8), (sliceL 80 768 256 sp_C_5_Bp_8, sliceL 80 768 256 sp_C_5_Bm_8), (sliceL 80 768 256 sp_C_6_Bp_8, sliceL 80 768 256 sp_C_6_Bm_8)] (by norm_num) (fun pm hpm => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hpm
      rcases hpm with rfl | rfl | rfl | rfl | rfl
      · exact fun m => ⟨lane_sliceL_lt (fun k _ => (sp_C_2_B_bd 8 _).1) m, lane_sliceL_lt (fun k _ => (sp_C_2_B_bd 8 _).2) m⟩
      · exact fun m => ⟨lane_sliceL_lt (fun k _ => (sp_C_3_B_bd 8 _).1) m, lane_sliceL_lt (fun k _ => (sp_C_3_B_bd 8 _).2) m⟩
      · exact fun m => ⟨lane_sliceL_lt (fun k _ => (sp_C_4_B_bd 8 _).1) m, lane_sliceL_lt (fun k _ => (sp_C_4_B_bd 8 _).2) m⟩
      · exact fun m => ⟨lane_sliceL_lt (fun k _ => (sp_C_5_B_bd 8 _).1) m, lane_sliceL_lt (fun k _ => (sp_C_5_B_bd 8 _).2) m⟩
      · exact fun m => ⟨lane_sliceL_lt (fun k _ => (sp_C_6_B_bd 8 _).1) m, lane_sliceL_lt (fun k _ => (sp_C_6_B_bd 8 _).2) m⟩) t
    have heq : (laneInt 80 (zone_C_3_bs.getD 8 (0, 0)).1 (zone_C_3_bs.getD 8 (0, 0)).2 t : ℝ) = (([(sliceL 80 768 256 sp_C_2_Bp_8, sliceL 80 768 256 sp_C_2_Bm_8), (sliceL 80 768 256 sp_C_3_Bp_8, sliceL 80 768 256 sp_C_3_Bm_8), (sliceL 80 768 256 sp_C_4_Bp_8, sliceL 80 768 256 sp_C_4_Bm_8), (sliceL 80 768 256 sp_C_5_Bp_8, sliceL 80 768 256 sp_C_5_Bm_8), (sliceL 80 768 256 sp_C_6_Bp_8, sliceL 80 768 256 sp_C_6_Bm_8)].map fun pm => laneInt 80 pm.1 pm.2 t).sum : ℝ) := by change (laneInt 80 z_C_3_bp_8 z_C_3_bm_8 t : ℝ) = _; rw [z_C_3_bp_8_eq, z_C_3_bm_8_eq]; exact_mod_cast hsl
    rw [heq]; simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, Int.cast_add, laneInt_sliceL 80 768 256 _ _ t _ht, show 768 + t = j - 2048 by omega, sp_C_2_BpFn, sp_C_2_BmFn, sp_C_3_BpFn, sp_C_3_BmFn, sp_C_4_BpFn, sp_C_4_BmFn, sp_C_5_BpFn, sp_C_5_BmFn, sp_C_6_BpFn, sp_C_6_BmFn]; norm_num; ring
  | 9 =>
    have hsl := sum_list_laneInt (W := 80) (B := 74) (by omega) [(sliceL 80 768 256 sp_C_2_Bp_9, sliceL 80 768 256 sp_C_2_Bm_9), (sliceL 80 768 256 sp_C_3_Bp_9, sliceL 80 768 256 sp_C_3_Bm_9), (sliceL 80 768 256 sp_C_4_Bp_9, sliceL 80 768 256 sp_C_4_Bm_9), (sliceL 80 768 256 sp_C_5_Bp_9, sliceL 80 768 256 sp_C_5_Bm_9), (sliceL 80 768 256 sp_C_6_Bp_9, sliceL 80 768 256 sp_C_6_Bm_9)] (by norm_num) (fun pm hpm => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hpm
      rcases hpm with rfl | rfl | rfl | rfl | rfl
      · exact fun m => ⟨lane_sliceL_lt (fun k _ => (sp_C_2_B_bd 9 _).1) m, lane_sliceL_lt (fun k _ => (sp_C_2_B_bd 9 _).2) m⟩
      · exact fun m => ⟨lane_sliceL_lt (fun k _ => (sp_C_3_B_bd 9 _).1) m, lane_sliceL_lt (fun k _ => (sp_C_3_B_bd 9 _).2) m⟩
      · exact fun m => ⟨lane_sliceL_lt (fun k _ => (sp_C_4_B_bd 9 _).1) m, lane_sliceL_lt (fun k _ => (sp_C_4_B_bd 9 _).2) m⟩
      · exact fun m => ⟨lane_sliceL_lt (fun k _ => (sp_C_5_B_bd 9 _).1) m, lane_sliceL_lt (fun k _ => (sp_C_5_B_bd 9 _).2) m⟩
      · exact fun m => ⟨lane_sliceL_lt (fun k _ => (sp_C_6_B_bd 9 _).1) m, lane_sliceL_lt (fun k _ => (sp_C_6_B_bd 9 _).2) m⟩) t
    have heq : (laneInt 80 (zone_C_3_bs.getD 9 (0, 0)).1 (zone_C_3_bs.getD 9 (0, 0)).2 t : ℝ) = (([(sliceL 80 768 256 sp_C_2_Bp_9, sliceL 80 768 256 sp_C_2_Bm_9), (sliceL 80 768 256 sp_C_3_Bp_9, sliceL 80 768 256 sp_C_3_Bm_9), (sliceL 80 768 256 sp_C_4_Bp_9, sliceL 80 768 256 sp_C_4_Bm_9), (sliceL 80 768 256 sp_C_5_Bp_9, sliceL 80 768 256 sp_C_5_Bm_9), (sliceL 80 768 256 sp_C_6_Bp_9, sliceL 80 768 256 sp_C_6_Bm_9)].map fun pm => laneInt 80 pm.1 pm.2 t).sum : ℝ) := by change (laneInt 80 z_C_3_bp_9 z_C_3_bm_9 t : ℝ) = _; rw [z_C_3_bp_9_eq, z_C_3_bm_9_eq]; exact_mod_cast hsl
    rw [heq]; simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, Int.cast_add, laneInt_sliceL 80 768 256 _ _ t _ht, show 768 + t = j - 2048 by omega, sp_C_2_BpFn, sp_C_2_BmFn, sp_C_3_BpFn, sp_C_3_BmFn, sp_C_4_BpFn, sp_C_4_BmFn, sp_C_5_BpFn, sp_C_5_BmFn, sp_C_6_BpFn, sp_C_6_BmFn]; norm_num; ring
  | 10 =>
    have hsl := sum_list_laneInt (W := 80) (B := 74) (by omega) [(sliceL 80 768 256 sp_C_3_Bp_10, sliceL 80 768 256 sp_C_3_Bm_10), (sliceL 80 768 256 sp_C_4_Bp_10, sliceL 80 768 256 sp_C_4_Bm_10), (sliceL 80 768 256 sp_C_5_Bp_10, sliceL 80 768 256 sp_C_5_Bm_10), (sliceL 80 768 256 sp_C_6_Bp_10, sliceL 80 768 256 sp_C_6_Bm_10)] (by norm_num) (fun pm hpm => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hpm
      rcases hpm with rfl | rfl | rfl | rfl
      · exact fun m => ⟨lane_sliceL_lt (fun k _ => (sp_C_3_B_bd 10 _).1) m, lane_sliceL_lt (fun k _ => (sp_C_3_B_bd 10 _).2) m⟩
      · exact fun m => ⟨lane_sliceL_lt (fun k _ => (sp_C_4_B_bd 10 _).1) m, lane_sliceL_lt (fun k _ => (sp_C_4_B_bd 10 _).2) m⟩
      · exact fun m => ⟨lane_sliceL_lt (fun k _ => (sp_C_5_B_bd 10 _).1) m, lane_sliceL_lt (fun k _ => (sp_C_5_B_bd 10 _).2) m⟩
      · exact fun m => ⟨lane_sliceL_lt (fun k _ => (sp_C_6_B_bd 10 _).1) m, lane_sliceL_lt (fun k _ => (sp_C_6_B_bd 10 _).2) m⟩) t
    have heq : (laneInt 80 (zone_C_3_bs.getD 10 (0, 0)).1 (zone_C_3_bs.getD 10 (0, 0)).2 t : ℝ) = (([(sliceL 80 768 256 sp_C_3_Bp_10, sliceL 80 768 256 sp_C_3_Bm_10), (sliceL 80 768 256 sp_C_4_Bp_10, sliceL 80 768 256 sp_C_4_Bm_10), (sliceL 80 768 256 sp_C_5_Bp_10, sliceL 80 768 256 sp_C_5_Bm_10), (sliceL 80 768 256 sp_C_6_Bp_10, sliceL 80 768 256 sp_C_6_Bm_10)].map fun pm => laneInt 80 pm.1 pm.2 t).sum : ℝ) := by change (laneInt 80 z_C_3_bp_10 z_C_3_bm_10 t : ℝ) = _; rw [z_C_3_bp_10_eq, z_C_3_bm_10_eq]; exact_mod_cast hsl
    rw [heq]; simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, Int.cast_add, laneInt_sliceL 80 768 256 _ _ t _ht, show 768 + t = j - 2048 by omega, sp_C_3_BpFn, sp_C_3_BmFn, sp_C_4_BpFn, sp_C_4_BmFn, sp_C_5_BpFn, sp_C_5_BmFn, sp_C_6_BpFn, sp_C_6_BmFn]; norm_num; ring
  | 11 =>
    have hsl := sum_list_laneInt (W := 80) (B := 74) (by omega) [(sliceL 80 768 256 sp_C_3_Bp_11, sliceL 80 768 256 sp_C_3_Bm_11), (sliceL 80 768 256 sp_C_4_Bp_11, sliceL 80 768 256 sp_C_4_Bm_11), (sliceL 80 768 256 sp_C_5_Bp_11, sliceL 80 768 256 sp_C_5_Bm_11), (sliceL 80 768 256 sp_C_6_Bp_11, sliceL 80 768 256 sp_C_6_Bm_11)] (by norm_num) (fun pm hpm => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hpm
      rcases hpm with rfl | rfl | rfl | rfl
      · exact fun m => ⟨lane_sliceL_lt (fun k _ => (sp_C_3_B_bd 11 _).1) m, lane_sliceL_lt (fun k _ => (sp_C_3_B_bd 11 _).2) m⟩
      · exact fun m => ⟨lane_sliceL_lt (fun k _ => (sp_C_4_B_bd 11 _).1) m, lane_sliceL_lt (fun k _ => (sp_C_4_B_bd 11 _).2) m⟩
      · exact fun m => ⟨lane_sliceL_lt (fun k _ => (sp_C_5_B_bd 11 _).1) m, lane_sliceL_lt (fun k _ => (sp_C_5_B_bd 11 _).2) m⟩
      · exact fun m => ⟨lane_sliceL_lt (fun k _ => (sp_C_6_B_bd 11 _).1) m, lane_sliceL_lt (fun k _ => (sp_C_6_B_bd 11 _).2) m⟩) t
    have heq : (laneInt 80 (zone_C_3_bs.getD 11 (0, 0)).1 (zone_C_3_bs.getD 11 (0, 0)).2 t : ℝ) = (([(sliceL 80 768 256 sp_C_3_Bp_11, sliceL 80 768 256 sp_C_3_Bm_11), (sliceL 80 768 256 sp_C_4_Bp_11, sliceL 80 768 256 sp_C_4_Bm_11), (sliceL 80 768 256 sp_C_5_Bp_11, sliceL 80 768 256 sp_C_5_Bm_11), (sliceL 80 768 256 sp_C_6_Bp_11, sliceL 80 768 256 sp_C_6_Bm_11)].map fun pm => laneInt 80 pm.1 pm.2 t).sum : ℝ) := by change (laneInt 80 z_C_3_bp_11 z_C_3_bm_11 t : ℝ) = _; rw [z_C_3_bp_11_eq, z_C_3_bm_11_eq]; exact_mod_cast hsl
    rw [heq]; simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, Int.cast_add, laneInt_sliceL 80 768 256 _ _ t _ht, show 768 + t = j - 2048 by omega, sp_C_3_BpFn, sp_C_3_BmFn, sp_C_4_BpFn, sp_C_4_BmFn, sp_C_5_BpFn, sp_C_5_BmFn, sp_C_6_BpFn, sp_C_6_BmFn]; norm_num; ring
  | 12 =>
    have hsl := sum_list_laneInt (W := 80) (B := 74) (by omega) [(sliceL 80 768 256 sp_C_4_Bp_12, sliceL 80 768 256 sp_C_4_Bm_12), (sliceL 80 768 256 sp_C_5_Bp_12, sliceL 80 768 256 sp_C_5_Bm_12), (sliceL 80 768 256 sp_C_6_Bp_12, sliceL 80 768 256 sp_C_6_Bm_12)] (by norm_num) (fun pm hpm => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hpm
      rcases hpm with rfl | rfl | rfl
      · exact fun m => ⟨lane_sliceL_lt (fun k _ => (sp_C_4_B_bd 12 _).1) m, lane_sliceL_lt (fun k _ => (sp_C_4_B_bd 12 _).2) m⟩
      · exact fun m => ⟨lane_sliceL_lt (fun k _ => (sp_C_5_B_bd 12 _).1) m, lane_sliceL_lt (fun k _ => (sp_C_5_B_bd 12 _).2) m⟩
      · exact fun m => ⟨lane_sliceL_lt (fun k _ => (sp_C_6_B_bd 12 _).1) m, lane_sliceL_lt (fun k _ => (sp_C_6_B_bd 12 _).2) m⟩) t
    have heq : (laneInt 80 (zone_C_3_bs.getD 12 (0, 0)).1 (zone_C_3_bs.getD 12 (0, 0)).2 t : ℝ) = (([(sliceL 80 768 256 sp_C_4_Bp_12, sliceL 80 768 256 sp_C_4_Bm_12), (sliceL 80 768 256 sp_C_5_Bp_12, sliceL 80 768 256 sp_C_5_Bm_12), (sliceL 80 768 256 sp_C_6_Bp_12, sliceL 80 768 256 sp_C_6_Bm_12)].map fun pm => laneInt 80 pm.1 pm.2 t).sum : ℝ) := by change (laneInt 80 z_C_3_bp_12 z_C_3_bm_12 t : ℝ) = _; rw [z_C_3_bp_12_eq, z_C_3_bm_12_eq]; exact_mod_cast hsl
    rw [heq]; simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, Int.cast_add, laneInt_sliceL 80 768 256 _ _ t _ht, show 768 + t = j - 2048 by omega, sp_C_4_BpFn, sp_C_4_BmFn, sp_C_5_BpFn, sp_C_5_BmFn, sp_C_6_BpFn, sp_C_6_BmFn]; norm_num; ring
  | 13 =>
    have hsl := sum_list_laneInt (W := 80) (B := 74) (by omega) [(sliceL 80 768 256 sp_C_5_Bp_13, sliceL 80 768 256 sp_C_5_Bm_13), (sliceL 80 768 256 sp_C_6_Bp_13, sliceL 80 768 256 sp_C_6_Bm_13)] (by norm_num) (fun pm hpm => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hpm
      rcases hpm with rfl | rfl
      · exact fun m => ⟨lane_sliceL_lt (fun k _ => (sp_C_5_B_bd 13 _).1) m, lane_sliceL_lt (fun k _ => (sp_C_5_B_bd 13 _).2) m⟩
      · exact fun m => ⟨lane_sliceL_lt (fun k _ => (sp_C_6_B_bd 13 _).1) m, lane_sliceL_lt (fun k _ => (sp_C_6_B_bd 13 _).2) m⟩) t
    have heq : (laneInt 80 (zone_C_3_bs.getD 13 (0, 0)).1 (zone_C_3_bs.getD 13 (0, 0)).2 t : ℝ) = (([(sliceL 80 768 256 sp_C_5_Bp_13, sliceL 80 768 256 sp_C_5_Bm_13), (sliceL 80 768 256 sp_C_6_Bp_13, sliceL 80 768 256 sp_C_6_Bm_13)].map fun pm => laneInt 80 pm.1 pm.2 t).sum : ℝ) := by change (laneInt 80 z_C_3_bp_13 z_C_3_bm_13 t : ℝ) = _; rw [z_C_3_bp_13_eq, z_C_3_bm_13_eq]; exact_mod_cast hsl
    rw [heq]; simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, Int.cast_add, laneInt_sliceL 80 768 256 _ _ t _ht, show 768 + t = j - 2048 by omega, sp_C_5_BpFn, sp_C_5_BmFn, sp_C_6_BpFn, sp_C_6_BmFn]; norm_num
  | 14 =>
    have hsl := sum_list_laneInt (W := 80) (B := 74) (by omega) [(sliceL 80 768 256 sp_C_5_Bp_14, sliceL 80 768 256 sp_C_5_Bm_14), (sliceL 80 768 256 sp_C_6_Bp_14, sliceL 80 768 256 sp_C_6_Bm_14)] (by norm_num) (fun pm hpm => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hpm
      rcases hpm with rfl | rfl
      · exact fun m => ⟨lane_sliceL_lt (fun k _ => (sp_C_5_B_bd 14 _).1) m, lane_sliceL_lt (fun k _ => (sp_C_5_B_bd 14 _).2) m⟩
      · exact fun m => ⟨lane_sliceL_lt (fun k _ => (sp_C_6_B_bd 14 _).1) m, lane_sliceL_lt (fun k _ => (sp_C_6_B_bd 14 _).2) m⟩) t
    have heq : (laneInt 80 (zone_C_3_bs.getD 14 (0, 0)).1 (zone_C_3_bs.getD 14 (0, 0)).2 t : ℝ) = (([(sliceL 80 768 256 sp_C_5_Bp_14, sliceL 80 768 256 sp_C_5_Bm_14), (sliceL 80 768 256 sp_C_6_Bp_14, sliceL 80 768 256 sp_C_6_Bm_14)].map fun pm => laneInt 80 pm.1 pm.2 t).sum : ℝ) := by change (laneInt 80 z_C_3_bp_14 z_C_3_bm_14 t : ℝ) = _; rw [z_C_3_bp_14_eq, z_C_3_bm_14_eq]; exact_mod_cast hsl
    rw [heq]; simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, Int.cast_add, laneInt_sliceL 80 768 256 _ _ t _ht, show 768 + t = j - 2048 by omega, sp_C_5_BpFn, sp_C_5_BmFn, sp_C_6_BpFn, sp_C_6_BmFn]; norm_num
  | _ + 15 => omega

lemma shard_C_3 : ∀ y : ℝ, (2 * (2816 : ℝ) - 1) / (2 * 32) ≤ y → y ≤ (2 * (3072 : ℝ) - 1) / (2 * 32) → 0 < gsum allTriples y := by
  refine grid_cover_pos (Q := 32) (j0 := 2816) (j1 := 3072) (by omega) (by omega) fun j hj1 hj2 u hu => ?_
  set t := j - 2816 with ht_def
  have ht : t < 256 := by omega
  push_cast
  set y := (j : ℝ) / 32 + u / (2 * 32) with hy_def
  have hy_ge : (2 * (2816 : ℝ) - 1) / (2 * 32) ≤ y := by (have hjR : (2816 : ℝ) ≤ j := by exact_mod_cast hj1); rw [abs_le] at hu; dsimp [y]; linarith only [hjR, hu.1]
  have hck := checkZoneShard_sound 80 3044684593770181004255538951564 8 256 zone_C_3_bs _ zone_C_3_fs zone_C_3_ok t ht hu
  have hsum_sp := shard_C_3_sp hj1 ht ht_def
  have hlen_bs : zone_C_3_bs.length = 14 + 1 := rfl
  push_cast at hck
  simp only [hlen_bs, List.map_map, Function.comp_def, Int.cast_sum, Int.cast_mul, apply_ite Int.cast, Int.cast_zero, show (18446744073709551616 : ℝ) = 2 ^ 64 by norm_num] at hck
  rw [zone_poly_split 14 (fun i => (laneInt 80 (zone_C_3_bs.getD i (0, 0)).1 (zone_C_3_bs.getD i (0, 0)).2 t : ℝ)) _ zone_C_3_fs t u] at hck
  have hsp_rew : ∑ i ∈ range (14 + 1), (laneInt 80 (zone_C_3_bs.getD i (0, 0)).1 (zone_C_3_bs.getD i (0, 0)).2 t : ℝ) / 2 ^ 64 * u ^ i = (∑ p ∈ range (9 + 1), (laneInt 80 (sp_C_2_BpFn p) (sp_C_2_BmFn p) (j - 2048) : ℝ) / 2 ^ 64 * u ^ p) + (∑ p ∈ range (11 + 1), (laneInt 80 (sp_C_3_BpFn p) (sp_C_3_BmFn p) (j - 2048) : ℝ) / 2 ^ 64 * u ^ p) + (∑ p ∈ range (12 + 1), (laneInt 80 (sp_C_4_BpFn p) (sp_C_4_BmFn p) (j - 2048) : ℝ) / 2 ^ 64 * u ^ p) + (∑ p ∈ range (14 + 1), (laneInt 80 (sp_C_5_BpFn p) (sp_C_5_BmFn p) (j - 2048) : ℝ) / 2 ^ 64 * u ^ p) + (∑ p ∈ range (14 + 1), (laneInt 80 (sp_C_6_BpFn p) (sp_C_6_BmFn p) (j - 2048) : ℝ) / 2 ^ 64 * u ^ p) := by
    have h1 : ∀ i ∈ range (14 + 1), (laneInt 80 (zone_C_3_bs.getD i (0, 0)).1 (zone_C_3_bs.getD i (0, 0)).2 t : ℝ) / 2 ^ 64 * u ^ i = (if i < 10 then (laneInt 80 (sp_C_2_BpFn i) (sp_C_2_BmFn i) (j - 2048) : ℝ) / 2 ^ 64 * u ^ i else 0) + (if i < 12 then (laneInt 80 (sp_C_3_BpFn i) (sp_C_3_BmFn i) (j - 2048) : ℝ) / 2 ^ 64 * u ^ i else 0) + (if i < 13 then (laneInt 80 (sp_C_4_BpFn i) (sp_C_4_BmFn i) (j - 2048) : ℝ) / 2 ^ 64 * u ^ i else 0) + (if i < 15 then (laneInt 80 (sp_C_5_BpFn i) (sp_C_5_BmFn i) (j - 2048) : ℝ) / 2 ^ 64 * u ^ i else 0) + (if i < 15 then (laneInt 80 (sp_C_6_BpFn i) (sp_C_6_BmFn i) (j - 2048) : ℝ) / 2 ^ 64 * u ^ i else 0) := fun i hi => by rw [hsum_sp i (Finset.mem_range.mp hi)]; simp only [add_div, add_mul, ite_div, zero_div, ite_mul, zero_mul]
    rw [Finset.sum_congr rfl h1]; simp only [Finset.sum_add_distrib]
    rw [sum_range_ite_lt_C (14 + 1) (9 + 1) _ (by omega), sum_range_ite_lt_C (14 + 1) (11 + 1) _ (by omega), sum_range_ite_lt_C (14 + 1) (12 + 1) _ (by omega), sum_range_ite_lt_C (14 + 1) (14 + 1) _ (by omega), sum_range_ite_lt_C (14 + 1) (14 + 1) _ (by omega)]
  have hg_eq := allTriples_eq_C y
  have hcTf := cT_ft_abs_le (y := y) (by linarith only [hy_ge])
  have htf_l : (0 : ℝ) ≤ ((1082747501 : ℝ) / 140737488355328) * gb (1 / 1024) 220 y := mul_nonneg (by norm_num) (by unfold gb; positivity)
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
  simp only [zone_C_3_fs, List.map_nil, List.sum_nil, add_zero] at hck
  rw [hsp_rew] at hck
  simp only [lane_zero, Nat.cast_zero, zero_div, add_zero] at hck
  linarith only [hck, hg_eq, htf_l, (abs_le.mp hcTf).1, (abs_le.mp hsp0).1, (abs_le.mp hft0).1, (abs_le.mp hsp1).1, (abs_le.mp hft1).1, (abs_le.mp hsp2).1, (abs_le.mp hft2).1, (abs_le.mp hsp3).1, (abs_le.mp hft3).1, (abs_le.mp hsp4).1, (abs_le.mp hft4).1, (abs_le.mp hsp5).1, (abs_le.mp hft5).1, (abs_le.mp hsp6).1, (abs_le.mp hft6).1, (abs_le.mp hsp7).1, (abs_le.mp hft7).1, (abs_le.mp hsp8).1, (abs_le.mp hft8).1, (abs_le.mp hsp9).1, (abs_le.mp hft9).1, (abs_le.mp hsp10).1, (abs_le.mp hft10).1, (abs_le.mp hsp11).1, (abs_le.mp hft11).1]

end SignUnc.Swar
