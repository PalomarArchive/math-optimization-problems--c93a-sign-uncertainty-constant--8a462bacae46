module

public import SUCert.SwarChunk
public import SUCert.SwarZone_A_2_d
import SUCert.SwarZone_A_2_q0

@[expose] public section

noncomputable section

namespace SignUnc.Swar

theorem zone_A_2_q2 :
    checkZoneShard 80 (laneMask 80) 247382569794691827681559358461074 8 64 (shiftBs (128 * 80) zone_A_2_bs) (0 >>> (128 * 80)) (shiftFs (128 * 80) zone_A_2_fs) = true := by decide +kernel

end SignUnc.Swar
