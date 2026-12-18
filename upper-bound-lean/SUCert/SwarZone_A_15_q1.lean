module

public import SUCert.SwarChunk
public import SUCert.SwarZone_A_15_d
import SUCert.SwarZone_A_15_q0

@[expose] public section

noncomputable section

namespace SignUnc.Swar

theorem zone_A_15_q1 :
    checkZoneShard 80 (laneMask 80) 109384479960426757306619660792502 8 128 (shiftBs (128 * 80) zone_A_15_bs) (0 >>> (128 * 80)) (shiftFs (128 * 80) zone_A_15_fs) = true := by decide +kernel

end SignUnc.Swar
