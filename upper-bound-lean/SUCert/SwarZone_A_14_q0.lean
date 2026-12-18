module

public import SUCert.SwarChunk
public import SUCert.SwarZone_A_14_d
import SUCert.SwarZone_A_1_q2

@[expose] public section

noncomputable section

namespace SignUnc.Swar

theorem zone_A_14_q0 :
    checkZoneShard 80 (laneMask 80) 109384479963560966854538319316583 8 128 (shiftBs (0 * 80) zone_A_14_bs) (0 >>> (0 * 80)) (shiftFs (0 * 80) zone_A_14_fs) = true := by decide +kernel

end SignUnc.Swar
