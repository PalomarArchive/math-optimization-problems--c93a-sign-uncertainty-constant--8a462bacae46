module

public import SUCert.SwarChunk
public import SUCert.SwarZone_A_10_d
import SUCert.SwarZone_A_10_q0
import SUCert.SwarZone_A_10_q1

@[expose] public section

noncomputable section

namespace SignUnc.Swar

theorem zone_A_10_ok :
    checkZoneShard 80 (laneMask 80) 143543486708252704755821916331124 8 256 zone_A_10_bs 0 zone_A_10_fs = true := by
  have h0 := checkZoneShard_add_from 80 (laneMask 80) 143543486708252704755821916331124 8 0 128 128 zone_A_10_bs 0 zone_A_10_fs zone_A_10_q0 zone_A_10_q1
  exact checkZoneShard_of_from0 80 (laneMask 80) 143543486708252704755821916331124 8 256 zone_A_10_bs 0 zone_A_10_fs h0
end SignUnc.Swar
