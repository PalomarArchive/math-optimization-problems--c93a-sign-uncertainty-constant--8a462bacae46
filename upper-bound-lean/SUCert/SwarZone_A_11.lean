module

public import SUCert.SwarChunk
public import SUCert.SwarZone_A_11_d
import SUCert.SwarZone_A_11_q0
import SUCert.SwarZone_A_11_q1

@[expose] public section

noncomputable section

namespace SignUnc.Swar

theorem zone_A_11_ok :
    checkZoneShard 80 (laneMask 80) 109409788837491931900622537294185 8 256 zone_A_11_bs 0 zone_A_11_fs = true := by
  have h0 := checkZoneShard_add_from 80 (laneMask 80) 109409788837491931900622537294185 8 0 128 128 zone_A_11_bs 0 zone_A_11_fs zone_A_11_q0 zone_A_11_q1
  exact checkZoneShard_of_from0 80 (laneMask 80) 109409788837491931900622537294185 8 256 zone_A_11_bs 0 zone_A_11_fs h0
end SignUnc.Swar
