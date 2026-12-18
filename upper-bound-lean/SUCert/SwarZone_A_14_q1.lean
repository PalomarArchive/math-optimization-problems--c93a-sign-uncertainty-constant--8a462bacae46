module

public import SUCert.SwarChunk
public import SUCert.SwarZone_A_14_d
import SUCert.SwarZone_A_13_q0

@[expose] public section

noncomputable section

namespace SignUnc.Swar

theorem zone_A_14_q1 :
    checkZoneShard 80 (laneMask 80) 109384479963560966854538319316583 8 128 (shiftBs (128 * 80) zone_A_14_bs) (0 >>> (128 * 80)) (shiftFs (128 * 80) zone_A_14_fs) = true := by decide +kernel

end SignUnc.Swar
