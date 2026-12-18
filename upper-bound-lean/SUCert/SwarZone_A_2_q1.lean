module

public import SUCert.SwarChunk
public import SUCert.SwarZone_A_2_d
import SUCert.SwarZone_A_12_q1

@[expose] public section

noncomputable section

namespace SignUnc.Swar

theorem zone_A_2_q1 :
    checkZoneShard 80 (laneMask 80) 247382569794691827681559358461074 8 64 (shiftBs (64 * 80) zone_A_2_bs) (0 >>> (64 * 80)) (shiftFs (64 * 80) zone_A_2_fs) = true := by decide +kernel

end SignUnc.Swar
