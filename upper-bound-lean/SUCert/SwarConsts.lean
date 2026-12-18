module

public import SUCert.SwarBaseCore

@[expose] public section

namespace SignUnc.Swar

theorem c_ch512_d0 : (match Ival.Ball.cosSinSmall 80 28 (Ival.Ball.divNat 512 (Ival.Ball.mulInt 1 (Ival.Ball.piB 80))) with | some (c, s) => ballNear64 18446396818965434987 16 (some c) && ballNear64 113187093788755730 16 (some s) | none => false) = true := by decide +kernel
theorem c_ch512_w : (match Ival.Ball.cosSinSmall 80 28 (Ival.Ball.divNat 512 (Ival.Ball.mulInt 2 (Ival.Ball.piB 80))) with | some (c, s) => ballNear64 18445355067807029948 16 (some c) && ballNear64 226369926147403917 16 (some s) | none => false) = true := by decide +kernel
theorem c_ch1024_d0 : (match Ival.Ball.cosSinSmall 80 28 (Ival.Ball.divNat 1024 (Ival.Ball.mulInt 1 (Ival.Ball.piB 80))) with | some (c, s) => ballNear64 18446657259819241109 16 (some c) && ballNear64 56593813235639762 16 (some s) | none => false) = true := by decide +kernel
theorem c_ch1024_w : (match Ival.Ball.cosSinSmall 80 28 (Ival.Ball.divNat 1024 (Ival.Ball.mulInt 2 (Ival.Ball.piB 80))) with | some (c, s) => ballNear64 18446396818965434987 16 (some c) && ballNear64 113187093788755730 16 (some s) | none => false) = true := by decide +kernel
theorem c_ch2048_d0 : (match Ival.Ball.cosSinSmall 80 28 (Ival.Ball.divNat 2048 (Ival.Ball.mulInt 1 (Ival.Ball.piB 80))) with | some (c, s) => ballNear64 18446722370224206390 16 (some c) && ballNear64 28296939910536374 16 (some s) | none => false) = true := by decide +kernel
theorem c_ch2048_w : (match Ival.Ball.cosSinSmall 80 28 (Ival.Ball.divNat 2048 (Ival.Ball.mulInt 2 (Ival.Ball.piB 80))) with | some (c, s) => ballNear64 18446657259819241109 16 (some c) && ballNear64 56593813235639762 16 (some s) | none => false) = true := by decide +kernel
theorem c_ch4096_d0 : (match Ival.Ball.cosSinSmall 80 28 (Ival.Ball.divNat 4096 (Ival.Ball.mulInt 1 (Ival.Ball.piB 80))) with | some (c, s) => ballNear64 18446738647837417334 16 (some c) && ballNear64 14148474116859585 16 (some s) | none => false) = true := by decide +kernel
theorem c_ch4096_w : (match Ival.Ball.cosSinSmall 80 28 (Ival.Ball.divNat 4096 (Ival.Ball.mulInt 2 (Ival.Ball.piB 80))) with | some (c, s) => ballNear64 18446722370224206390 16 (some c) && ballNear64 28296939910536374 16 (some s) | none => false) = true := by decide +kernel
theorem c_ch8192_d0 : (match Ival.Ball.cosSinSmall 80 28 (Ival.Ball.divNat 8192 (Ival.Ball.mulInt 1 (Ival.Ball.piB 80))) with | some (c, s) => ballNear64 18446742717241468172 16 (some c) && ballNear64 7074237578628774 16 (some s) | none => false) = true := by decide +kernel
theorem c_ch8192_w : (match Ival.Ball.cosSinSmall 80 28 (Ival.Ball.divNat 8192 (Ival.Ball.mulInt 2 (Ival.Ball.piB 80))) with | some (c, s) => ballNear64 18446738647837417334 16 (some c) && ballNear64 14148474116859585 16 (some s) | none => false) = true := by decide +kernel
theorem c_ch16384_d0 : (match Ival.Ball.cosSinSmall 80 28 (Ival.Ball.divNat 16384 (Ival.Ball.mulInt 1 (Ival.Ball.piB 80))) with | some (c, s) => ballNear64 18446743734592527638 16 (some c) && ballNear64 3537118854339262 16 (some s) | none => false) = true := by decide +kernel
theorem c_ch16384_w : (match Ival.Ball.cosSinSmall 80 28 (Ival.Ball.divNat 16384 (Ival.Ball.mulInt 2 (Ival.Ball.piB 80))) with | some (c, s) => ballNear64 18446742717241468172 16 (some c) && ballNear64 7074237578628774 16 (some s) | none => false) = true := by decide +kernel
theorem c_ch32768_d0 : (match Ival.Ball.cosSinSmall 80 28 (Ival.Ball.divNat 32768 (Ival.Ball.mulInt 1 (Ival.Ball.piB 80))) with | some (c, s) => ballNear64 18446743988930295427 16 (some c) && ballNear64 1768559435297740 16 (some s) | none => false) = true := by decide +kernel
theorem c_ch32768_w : (match Ival.Ball.cosSinSmall 80 28 (Ival.Ball.divNat 32768 (Ival.Ball.mulInt 2 (Ival.Ball.piB 80))) with | some (c, s) => ballNear64 18446743734592527638 16 (some c) && ballNear64 3537118854339262 16 (some s) | none => false) = true := by decide +kernel
theorem c_sp_A_0_d0 : ballNear64 18446688806309906054 16 (Ival.Ball.expB' 80 28 (Ival.Ball.divNat 1048576 (Ival.Ball.mulInt (-1) (Ival.Ball.piB 80)))) = true := by decide +kernel
theorem c_sp_A_0_w : ballNear64 18446633539075844480 16 (Ival.Ball.expB' 80 28 (Ival.Ball.divNat 524288 (Ival.Ball.mulInt (-1) (Ival.Ball.piB 80)))) = true := by decide +kernel
theorem c_sp_A_0_al : ballNear64 (-55267482437722) 16 (some (Ival.Ball.divNat 1048576 (Ival.Ball.mulInt (-1) (Ival.Ball.piB 80)))) = true := by decide +kernel
theorem c_sp_A_0_tb : ballNear64 (-27633741218861) 16 (some (Ival.Ball.divNat 2097152 (Ival.Ball.mulInt (-1) (Ival.Ball.piB 80)))) = true := by decide +kernel
theorem c_sp_A_0_tail : ballLeRat 190691 5000000000000000 (Ival.Ball.expB' 80 28 (Ival.Ball.divNat 4194304 (Ival.Ball.mulInt (-32569849) (Ival.Ball.piB 80)))) = true := by decide +kernel
theorem c_sp_A_1_d0 : ballNear64 18446633539075844480 16 (Ival.Ball.expB' 80 28 (Ival.Ball.divNat 524288 (Ival.Ball.mulInt (-1) (Ival.Ball.piB 80)))) = true := by decide +kernel
theorem c_sp_A_1_w : ballNear64 18446523005104471314 16 (Ival.Ball.expB' 80 28 (Ival.Ball.divNat 262144 (Ival.Ball.mulInt (-1) (Ival.Ball.piB 80)))) = true := by decide +kernel
theorem c_sp_A_1_al : ballNear64 (-110534964875444) 16 (some (Ival.Ball.divNat 524288 (Ival.Ball.mulInt (-1) (Ival.Ball.piB 80)))) = true := by decide +kernel
theorem c_sp_A_1_tb : ballNear64 (-55267482437722) 16 (some (Ival.Ball.divNat 1048576 (Ival.Ball.mulInt (-1) (Ival.Ball.piB 80)))) = true := by decide +kernel
theorem c_sp_A_1_tail : ballLeRat 253809 10000000000000000 (Ival.Ball.expB' 80 28 (Ival.Ball.divNat 2097152 (Ival.Ball.mulInt (-16556761) (Ival.Ball.piB 80)))) = true := by decide +kernel
theorem c_sp_A_2_d0 : ballNear64 18446523005104471314 16 (Ival.Ball.expB' 80 28 (Ival.Ball.divNat 262144 (Ival.Ball.mulInt (-1) (Ival.Ball.piB 80)))) = true := by decide +kernel
theorem c_sp_A_2_w : ballNear64 18446301939148711021 16 (Ival.Ball.expB' 80 28 (Ival.Ball.divNat 131072 (Ival.Ball.mulInt (-1) (Ival.Ball.piB 80)))) = true := by decide +kernel
theorem c_sp_A_2_al : ballNear64 (-221069929750889) 16 (some (Ival.Ball.divNat 262144 (Ival.Ball.mulInt (-1) (Ival.Ball.piB 80)))) = true := by decide +kernel
theorem c_sp_A_2_tb : ballNear64 (-110534964875444) 16 (some (Ival.Ball.divNat 524288 (Ival.Ball.mulInt (-1) (Ival.Ball.piB 80)))) = true := by decide +kernel
theorem c_sp_A_2_tail : ballLeRat 375529 50000000000000000 (Ival.Ball.expB' 80 28 (Ival.Ball.divNat 1048576 (Ival.Ball.mulInt (-8684809) (Ival.Ball.piB 80)))) = true := by decide +kernel
theorem c_sp_A_3_d0 : ballNear64 18446301939148711021 16 (Ival.Ball.expB' 80 28 (Ival.Ball.divNat 131072 (Ival.Ball.mulInt (-1) (Ival.Ball.piB 80)))) = true := by decide +kernel
theorem c_sp_A_3_w : ballNear64 18445859815185023457 16 (Ival.Ball.expB' 80 28 (Ival.Ball.divNat 65536 (Ival.Ball.mulInt (-1) (Ival.Ball.piB 80)))) = true := by decide +kernel
theorem c_sp_A_3_al : ballNear64 (-442139859501778) 16 (some (Ival.Ball.divNat 131072 (Ival.Ball.mulInt (-1) (Ival.Ball.piB 80)))) = true := by decide +kernel
theorem c_sp_A_3_tb : ballNear64 (-221069929750889) 16 (some (Ival.Ball.divNat 262144 (Ival.Ball.mulInt (-1) (Ival.Ball.piB 80)))) = true := by decide +kernel
theorem c_sp_A_3_tail : ballLeRat 232233 50000000000000000 (Ival.Ball.expB' 80 28 (Ival.Ball.divNat 524288 (Ival.Ball.mulInt (-4422609) (Ival.Ball.piB 80)))) = true := by decide +kernel
theorem c_sp_A_4_d0 : ballNear64 18445859815185023457 16 (Ival.Ball.expB' 80 28 (Ival.Ball.divNat 65536 (Ival.Ball.mulInt (-1) (Ival.Ball.piB 80)))) = true := by decide +kernel
theorem c_sp_A_4_w : ballNear64 18444975599048091455 16 (Ival.Ball.expB' 80 28 (Ival.Ball.divNat 32768 (Ival.Ball.mulInt (-1) (Ival.Ball.piB 80)))) = true := by decide +kernel
theorem c_sp_A_4_al : ballNear64 (-884279719003555) 16 (some (Ival.Ball.divNat 65536 (Ival.Ball.mulInt (-1) (Ival.Ball.piB 80)))) = true := by decide +kernel
theorem c_sp_A_4_tb : ballNear64 (-442139859501778) 16 (some (Ival.Ball.divNat 131072 (Ival.Ball.mulInt (-1) (Ival.Ball.piB 80)))) = true := by decide +kernel
theorem c_sp_A_4_tail : ballLeRat 49957 10000000000000000 (Ival.Ball.expB' 80 28 (Ival.Ball.divNat 262144 (Ival.Ball.mulInt (-2205225) (Ival.Ball.piB 80)))) = true := by decide +kernel
theorem c_sp_A_5_d0 : ballNear64 18444975599048091455 16 (Ival.Ball.expB' 80 28 (Ival.Ball.divNat 32768 (Ival.Ball.mulInt (-1) (Ival.Ball.piB 80)))) = true := by decide +kernel
theorem c_sp_A_5_w : ballNear64 18443207293928888494 16 (Ival.Ball.expB' 80 28 (Ival.Ball.divNat 16384 (Ival.Ball.mulInt (-1) (Ival.Ball.piB 80)))) = true := by decide +kernel
theorem c_sp_A_5_al : ballNear64 (-1768559438007110) 16 (some (Ival.Ball.divNat 32768 (Ival.Ball.mulInt (-1) (Ival.Ball.piB 80)))) = true := by decide +kernel
theorem c_sp_A_5_tb : ballNear64 (-884279719003555) 16 (some (Ival.Ball.divNat 65536 (Ival.Ball.mulInt (-1) (Ival.Ball.piB 80)))) = true := by decide +kernel
theorem c_sp_A_5_tail : ballLeRat 10571 5000000000000000 (Ival.Ball.expB' 80 28 (Ival.Ball.divNat 131072 (Ival.Ball.mulInt (-1138489) (Ival.Ball.piB 80)))) = true := by decide +kernel
theorem c_sp_A_6_d0 : ballNear64 18443207293928888494 16 (Ival.Ball.expB' 80 28 (Ival.Ball.divNat 16384 (Ival.Ball.mulInt (-1) (Ival.Ball.piB 80)))) = true := by decide +kernel
theorem c_sp_A_6_w : ballNear64 18439671192252240200 16 (Ival.Ball.expB' 80 28 (Ival.Ball.divNat 8192 (Ival.Ball.mulInt (-1) (Ival.Ball.piB 80)))) = true := by decide +kernel
theorem c_sp_A_6_al : ballNear64 (-3537118876014220) 16 (some (Ival.Ball.divNat 16384 (Ival.Ball.mulInt (-1) (Ival.Ball.piB 80)))) = true := by decide +kernel
theorem c_sp_A_6_tb : ballNear64 (-1768559438007110) 16 (some (Ival.Ball.divNat 32768 (Ival.Ball.mulInt (-1) (Ival.Ball.piB 80)))) = true := by decide +kernel
theorem c_sp_A_6_tail : ballLeRat 39127 4000000000000000 (Ival.Ball.expB' 80 28 (Ival.Ball.divNat 65536 (Ival.Ball.mulInt (-537289) (Ival.Ball.piB 80)))) = true := by decide +kernel
theorem c_sp_A_7_d0 : ballNear64 18439671192252240200 16 (Ival.Ball.expB' 80 28 (Ival.Ball.divNat 8192 (Ival.Ball.mulInt (-1) (Ival.Ball.piB 80)))) = true := by decide +kernel
theorem c_sp_A_7_w : ballNear64 18432601022690963623 16 (Ival.Ball.expB' 80 28 (Ival.Ball.divNat 4096 (Ival.Ball.mulInt (-1) (Ival.Ball.piB 80)))) = true := by decide +kernel
theorem c_sp_A_7_al : ballNear64 (-7074237752028440) 16 (some (Ival.Ball.divNat 8192 (Ival.Ball.mulInt (-1) (Ival.Ball.piB 80)))) = true := by decide +kernel
theorem c_sp_A_7_tb : ballNear64 (-3537118876014220) 16 (some (Ival.Ball.divNat 16384 (Ival.Ball.mulInt (-1) (Ival.Ball.piB 80)))) = true := by decide +kernel
theorem c_sp_A_7_tail : ballLeRat 244691 10000000000000000 (Ival.Ball.expB' 80 28 (Ival.Ball.divNat 32768 (Ival.Ball.mulInt (-259081) (Ival.Ball.piB 80)))) = true := by decide +kernel
theorem c_sp_A_8_d0 : ballNear64 18432601022690963623 16 (Ival.Ball.expB' 80 28 (Ival.Ball.divNat 4096 (Ival.Ball.mulInt (-1) (Ival.Ball.piB 80)))) = true := by decide +kernel
theorem c_sp_A_8_w : ballNear64 18418468815097714819 16 (Ival.Ball.expB' 80 28 (Ival.Ball.divNat 2048 (Ival.Ball.mulInt (-1) (Ival.Ball.piB 80)))) = true := by decide +kernel
theorem c_sp_A_8_al : ballNear64 (-14148475504056881) 16 (some (Ival.Ball.divNat 4096 (Ival.Ball.mulInt (-1) (Ival.Ball.piB 80)))) = true := by decide +kernel
theorem c_sp_A_8_tb : ballNear64 (-7074237752028440) 16 (some (Ival.Ball.divNat 8192 (Ival.Ball.mulInt (-1) (Ival.Ball.piB 80)))) = true := by decide +kernel
theorem c_sp_A_8_tail : ballLeRat 30181 2500000000000000 (Ival.Ball.expB' 80 28 (Ival.Ball.divNat 16384 (Ival.Ball.mulInt (-133225) (Ival.Ball.piB 80)))) = true := by decide +kernel
theorem c_sp_A_9_d0 : ballNear64 18418468815097714819 16 (Ival.Ball.expB' 80 28 (Ival.Ball.divNat 2048 (Ival.Ball.mulInt (-1) (Ival.Ball.piB 80)))) = true := by decide +kernel
theorem c_sp_A_9_w : ballNear64 18390236896939151057 16 (Ival.Ball.expB' 80 28 (Ival.Ball.divNat 1024 (Ival.Ball.mulInt (-1) (Ival.Ball.piB 80)))) = true := by decide +kernel
theorem c_sp_A_9_al : ballNear64 (-28296951008113761) 16 (some (Ival.Ball.divNat 2048 (Ival.Ball.mulInt (-1) (Ival.Ball.piB 80)))) = true := by decide +kernel
theorem c_sp_A_9_tb : ballNear64 (-14148475504056881) 16 (some (Ival.Ball.divNat 4096 (Ival.Ball.mulInt (-1) (Ival.Ball.piB 80)))) = true := by decide +kernel
theorem c_sp_A_9_tail : ballLeRat 56613 12500000000000000 (Ival.Ball.expB' 80 28 (Ival.Ball.divNat 8192 (Ival.Ball.mulInt (-69169) (Ival.Ball.piB 80)))) = true := by decide +kernel
theorem c_sp_A_9_post : ballLeRat 1 100000000000000000000 (Ival.Ball.expB' 80 28 (Ival.Ball.divNat 8192 (Ival.Ball.mulInt (-261121) (Ival.Ball.piB 80)))) = true := by decide +kernel
theorem c_sp_A_10_d0 : ballNear64 18390236896939151057 16 (Ival.Ball.expB' 80 28 (Ival.Ball.divNat 1024 (Ival.Ball.mulInt (-1) (Ival.Ball.piB 80)))) = true := by decide +kernel
theorem c_sp_A_10_w : ballNear64 18333902816353844326 16 (Ival.Ball.expB' 80 28 (Ival.Ball.divNat 512 (Ival.Ball.mulInt (-1) (Ival.Ball.piB 80)))) = true := by decide +kernel
theorem c_sp_A_10_al : ballNear64 (-56593902016227522) 16 (some (Ival.Ball.divNat 1024 (Ival.Ball.mulInt (-1) (Ival.Ball.piB 80)))) = true := by decide +kernel
theorem c_sp_A_10_tb : ballNear64 (-28296951008113761) 16 (some (Ival.Ball.divNat 2048 (Ival.Ball.mulInt (-1) (Ival.Ball.piB 80)))) = true := by decide +kernel
theorem c_sp_A_10_tail : ballLeRat 596699 100000000000000000 (Ival.Ball.expB' 80 28 (Ival.Ball.divNat 4096 (Ival.Ball.mulInt (-34225) (Ival.Ball.piB 80)))) = true := by decide +kernel
theorem c_sp_A_10_post : ballLeRat 1 100000000000000000000 (Ival.Ball.expB' 80 28 (Ival.Ball.divNat 4096 (Ival.Ball.mulInt (-261121) (Ival.Ball.piB 80)))) = true := by decide +kernel
theorem c_sp_A_11_d0 : ballNear64 18333902816353844326 16 (Ival.Ball.expB' 80 28 (Ival.Ball.divNat 512 (Ival.Ball.mulInt (-1) (Ival.Ball.piB 80)))) = true := by decide +kernel
theorem c_sp_A_11_w : ballNear64 18221751824408159412 16 (Ival.Ball.expB' 80 28 (Ival.Ball.divNat 256 (Ival.Ball.mulInt (-1) (Ival.Ball.piB 80)))) = true := by decide +kernel
theorem c_sp_A_11_al : ballNear64 (-113187804032455044) 16 (some (Ival.Ball.divNat 512 (Ival.Ball.mulInt (-1) (Ival.Ball.piB 80)))) = true := by decide +kernel
theorem c_sp_A_11_tb : ballNear64 (-56593902016227522) 16 (some (Ival.Ball.divNat 1024 (Ival.Ball.mulInt (-1) (Ival.Ball.piB 80)))) = true := by decide +kernel
theorem c_sp_A_11_tail : ballLeRat 553917 100000000000000000 (Ival.Ball.expB' 80 28 (Ival.Ball.divNat 2048 (Ival.Ball.mulInt (-17161) (Ival.Ball.piB 80)))) = true := by decide +kernel
theorem c_sp_A_11_post : ballLeRat 1 100000000000000000000 (Ival.Ball.expB' 80 28 (Ival.Ball.divNat 2048 (Ival.Ball.mulInt (-261121) (Ival.Ball.piB 80)))) = true := by decide +kernel
theorem c_ev_A_0_e0 : ballNear64 407690845446469955 16 (Ival.Ball.expB' 80 28 (Ival.Ball.divNat 16384 (Ival.Ball.mulInt (-19881) (Ival.Ball.piB 80)))) = true := by decide +kernel
theorem c_ev_A_0_d0 : ballNear64 17953831274901300346 16 (Ival.Ball.expB' 80 28 (Ival.Ball.divNat 65536 (Ival.Ball.mulInt (-565) (Ival.Ball.piB 80)))) = true := by decide +kernel
theorem c_ev_A_0_w : ballNear64 18444975599048091455 16 (Ival.Ball.expB' 80 28 (Ival.Ball.divNat 32768 (Ival.Ball.mulInt (-1) (Ival.Ball.piB 80)))) = true := by decide +kernel
theorem c_ev_A_0_al : ballNear64 (-884279719003555) 16 (some (Ival.Ball.divNat 65536 (Ival.Ball.mulInt (-1) (Ival.Ball.piB 80)))) = true := by decide +kernel
theorem c_ev_A_0_tb : ballNear64 (-442139859501778) 16 (some (Ival.Ball.divNat 131072 (Ival.Ball.mulInt (-1) (Ival.Ball.piB 80)))) = true := by decide +kernel
theorem c_ev_A_0_eylo : ballLeRat 226257 10000000 (Ival.Ball.expB' 80 28 (Ival.Ball.divNat 262144 (Ival.Ball.mulInt (-316969) (Ival.Ball.piB 80)))) = true := by decide +kernel
theorem c_ft_A_0_alu : ballNear64 56593902016227522 16 (some (Ival.Ball.divNat 1024 (Ival.Ball.mulInt 1 (Ival.Ball.piB 80)))) = true := by decide +kernel
theorem c_ft_A_0_post : ballLeRat 27263 25000000000000000 (Ival.Ball.expB' 80 28 (Ival.Ball.divNat 262144 (Ival.Ball.mulInt (-2356225) (Ival.Ball.piB 80)))) = true := by decide +kernel
theorem c_ev_A_1_e0 : ballNear64 2742365527632176603 16 (Ival.Ball.expB' 80 28 (Ival.Ball.divNat 32768 (Ival.Ball.mulInt (-19881) (Ival.Ball.piB 80)))) = true := by decide +kernel
theorem c_ev_A_1_d0 : ballNear64 18198618922068420679 16 (Ival.Ball.expB' 80 28 (Ival.Ball.divNat 131072 (Ival.Ball.mulInt (-565) (Ival.Ball.piB 80)))) = true := by decide +kernel
theorem c_ev_A_1_w : ballNear64 18445859815185023457 16 (Ival.Ball.expB' 80 28 (Ival.Ball.divNat 65536 (Ival.Ball.mulInt (-1) (Ival.Ball.piB 80)))) = true := by decide +kernel
theorem c_ev_A_1_al : ballNear64 (-442139859501778) 16 (some (Ival.Ball.divNat 131072 (Ival.Ball.mulInt (-1) (Ival.Ball.piB 80)))) = true := by decide +kernel
theorem c_ev_A_1_tb : ballNear64 (-221069929750889) 16 (some (Ival.Ball.divNat 262144 (Ival.Ball.mulInt (-1) (Ival.Ball.piB 80)))) = true := by decide +kernel
theorem c_ev_A_1_eylo : ballLeRat 151169 1000000 (Ival.Ball.expB' 80 28 (Ival.Ball.divNat 524288 (Ival.Ball.mulInt (-316969) (Ival.Ball.piB 80)))) = true := by decide +kernel
theorem c_ft_A_1_alu : ballNear64 56593902016227522 16 (some (Ival.Ball.divNat 1024 (Ival.Ball.mulInt 1 (Ival.Ball.piB 80)))) = true := by decide +kernel
theorem c_ft_A_1_post : ballLeRat 91 5000000000000000000 (Ival.Ball.expB' 80 28 (Ival.Ball.divNat 524288 (Ival.Ball.mulInt (-6548481) (Ival.Ball.piB 80)))) = true := by decide +kernel
theorem c_ev_A_2_e0 : ballNear64 7112504133200501794 16 (Ival.Ball.expB' 80 28 (Ival.Ball.divNat 65536 (Ival.Ball.mulInt (-19881) (Ival.Ball.piB 80)))) = true := by decide +kernel
theorem c_ev_A_2_d0 : ballNear64 18322261480242119597 16 (Ival.Ball.expB' 80 28 (Ival.Ball.divNat 262144 (Ival.Ball.mulInt (-565) (Ival.Ball.piB 80)))) = true := by decide +kernel
theorem c_ev_A_2_w : ballNear64 18446301939148711021 16 (Ival.Ball.expB' 80 28 (Ival.Ball.divNat 131072 (Ival.Ball.mulInt (-1) (Ival.Ball.piB 80)))) = true := by decide +kernel
theorem c_ev_A_2_al : ballNear64 (-221069929750889) 16 (some (Ival.Ball.divNat 262144 (Ival.Ball.mulInt (-1) (Ival.Ball.piB 80)))) = true := by decide +kernel
theorem c_ev_A_2_tb : ballNear64 (-110534964875444) 16 (some (Ival.Ball.divNat 524288 (Ival.Ball.mulInt (-1) (Ival.Ball.piB 80)))) = true := by decide +kernel
theorem c_ev_A_2_eylo : ballLeRat 48843 125000 (Ival.Ball.expB' 80 28 (Ival.Ball.divNat 1048576 (Ival.Ball.mulInt (-316969) (Ival.Ball.piB 80)))) = true := by decide +kernel
theorem c_ft_A_2_alu : ballNear64 28296951008113761 16 (some (Ival.Ball.divNat 2048 (Ival.Ball.mulInt 1 (Ival.Ball.piB 80)))) = true := by decide +kernel
theorem c_ft_A_2_post : ballLeRat 13383 12500000000000000 (Ival.Ball.expB' 80 28 (Ival.Ball.divNat 1048576 (Ival.Ball.mulInt (-9431041) (Ival.Ball.piB 80)))) = true := by decide +kernel
theorem c_ev_A_3_e0 : ballNear64 11454367877292532976 16 (Ival.Ball.expB' 80 28 (Ival.Ball.divNat 131072 (Ival.Ball.mulInt (-19881) (Ival.Ball.piB 80)))) = true := by decide +kernel
theorem c_ev_A_3_d0 : ballNear64 18384397416766564137 16 (Ival.Ball.expB' 80 28 (Ival.Ball.divNat 524288 (Ival.Ball.mulInt (-565) (Ival.Ball.piB 80)))) = true := by decide +kernel
theorem c_ev_A_3_w : ballNear64 18446523005104471314 16 (Ival.Ball.expB' 80 28 (Ival.Ball.divNat 262144 (Ival.Ball.mulInt (-1) (Ival.Ball.piB 80)))) = true := by decide +kernel
theorem c_ev_A_3_al : ballNear64 (-110534964875444) 16 (some (Ival.Ball.divNat 524288 (Ival.Ball.mulInt (-1) (Ival.Ball.piB 80)))) = true := by decide +kernel
theorem c_ev_A_3_tb : ballNear64 (-55267482437722) 16 (some (Ival.Ball.divNat 1048576 (Ival.Ball.mulInt (-1) (Ival.Ball.piB 80)))) = true := by decide +kernel
theorem c_ev_A_3_eylo : ballLeRat 628213 1000000 (Ival.Ball.expB' 80 28 (Ival.Ball.divNat 2097152 (Ival.Ball.mulInt (-316969) (Ival.Ball.piB 80)))) = true := by decide +kernel
theorem c_ft_A_3_alu : ballNear64 28296951008113761 16 (some (Ival.Ball.divNat 2048 (Ival.Ball.mulInt 1 (Ival.Ball.piB 80)))) = true := by decide +kernel
theorem c_ft_A_3_post : ballLeRat 310969 10000000000000000000 (Ival.Ball.expB' 80 28 (Ival.Ball.divNat 2097152 (Ival.Ball.mulInt (-21224449) (Ival.Ball.piB 80)))) = true := by decide +kernel
theorem c_ev_A_4_e0 : ballNear64 14536017087171268498 16 (Ival.Ball.expB' 80 28 (Ival.Ball.divNat 262144 (Ival.Ball.mulInt (-19881) (Ival.Ball.piB 80)))) = true := by decide +kernel
theorem c_ev_A_4_d0 : ballNear64 18415544360579184538 16 (Ival.Ball.expB' 80 28 (Ival.Ball.divNat 1048576 (Ival.Ball.mulInt (-565) (Ival.Ball.piB 80)))) = true := by decide +kernel
theorem c_ev_A_4_w : ballNear64 18446633539075844480 16 (Ival.Ball.expB' 80 28 (Ival.Ball.divNat 524288 (Ival.Ball.mulInt (-1) (Ival.Ball.piB 80)))) = true := by decide +kernel
theorem c_ev_A_4_al : ballNear64 (-55267482437722) 16 (some (Ival.Ball.divNat 1048576 (Ival.Ball.mulInt (-1) (Ival.Ball.piB 80)))) = true := by decide +kernel
theorem c_ev_A_4_tb : ballNear64 (-27633741218861) 16 (some (Ival.Ball.divNat 2097152 (Ival.Ball.mulInt (-1) (Ival.Ball.piB 80)))) = true := by decide +kernel
theorem c_ev_A_4_eylo : ballLeRat 796553 1000000 (Ival.Ball.expB' 80 28 (Ival.Ball.divNat 4194304 (Ival.Ball.mulInt (-316969) (Ival.Ball.piB 80)))) = true := by decide +kernel
theorem c_ft_A_4_alu : ballNear64 28296951008113761 16 (some (Ival.Ball.divNat 2048 (Ival.Ball.mulInt 1 (Ival.Ball.piB 80)))) = true := by decide +kernel
theorem c_ft_A_4_post : ballLeRat 106083 100000000000000000 (Ival.Ball.expB' 80 28 (Ival.Ball.divNat 4194304 (Ival.Ball.mulInt (-37736449) (Ival.Ball.piB 80)))) = true := by decide +kernel
theorem c_ev_A_5_e0 : ballNear64 16375047696361601008 16 (Ival.Ball.expB' 80 28 (Ival.Ball.divNat 524288 (Ival.Ball.mulInt (-19881) (Ival.Ball.piB 80)))) = true := by decide +kernel
theorem c_ev_A_5_d0 : ballNear64 18431137615395568048 16 (Ival.Ball.expB' 80 28 (Ival.Ball.divNat 2097152 (Ival.Ball.mulInt (-565) (Ival.Ball.piB 80)))) = true := by decide +kernel
theorem c_ev_A_5_w : ballNear64 18446688806309906054 16 (Ival.Ball.expB' 80 28 (Ival.Ball.divNat 1048576 (Ival.Ball.mulInt (-1) (Ival.Ball.piB 80)))) = true := by decide +kernel
theorem c_ev_A_5_al : ballNear64 (-27633741218861) 16 (some (Ival.Ball.divNat 2097152 (Ival.Ball.mulInt (-1) (Ival.Ball.piB 80)))) = true := by decide +kernel
theorem c_ev_A_5_tb : ballNear64 (-13816870609431) 16 (some (Ival.Ball.divNat 4194304 (Ival.Ball.mulInt (-1) (Ival.Ball.piB 80)))) = true := by decide +kernel
theorem c_ev_A_5_eylo : ballLeRat 17939 20000 (Ival.Ball.expB' 80 28 (Ival.Ball.divNat 8388608 (Ival.Ball.mulInt (-316969) (Ival.Ball.piB 80)))) = true := by decide +kernel
theorem c_ft_A_5_alu : ballNear64 28296951008113761 16 (some (Ival.Ball.divNat 2048 (Ival.Ball.mulInt 1 (Ival.Ball.piB 80)))) = true := by decide +kernel
theorem c_ft_A_5_post : ballLeRat 959043 1000000000000000000 (Ival.Ball.expB' 80 28 (Ival.Ball.divNat 8388608 (Ival.Ball.mulInt (-75742209) (Ival.Ball.piB 80)))) = true := by decide +kernel
theorem c_ev_A_6_e0 : ballNear64 17380055064629962461 16 (Ival.Ball.expB' 80 28 (Ival.Ball.divNat 1048576 (Ival.Ball.mulInt (-19881) (Ival.Ball.piB 80)))) = true := by decide +kernel
theorem c_ev_A_6_d0 : ballNear64 18438939193416832566 16 (Ival.Ball.expB' 80 28 (Ival.Ball.divNat 4194304 (Ival.Ball.mulInt (-565) (Ival.Ball.piB 80)))) = true := by decide +kernel
theorem c_ev_A_6_w : ballNear64 18446716439989030805 16 (Ival.Ball.expB' 80 28 (Ival.Ball.divNat 2097152 (Ival.Ball.mulInt (-1) (Ival.Ball.piB 80)))) = true := by decide +kernel
theorem c_ev_A_6_al : ballNear64 (-13816870609431) 16 (some (Ival.Ball.divNat 4194304 (Ival.Ball.mulInt (-1) (Ival.Ball.piB 80)))) = true := by decide +kernel
theorem c_ev_A_6_tb : ballNear64 (-6908435304715) 16 (some (Ival.Ball.divNat 8388608 (Ival.Ball.mulInt (-1) (Ival.Ball.piB 80)))) = true := by decide +kernel
theorem c_ev_A_6_eylo : ballLeRat 951799 1000000 (Ival.Ball.expB' 80 28 (Ival.Ball.divNat 16777216 (Ival.Ball.mulInt (-316969) (Ival.Ball.piB 80)))) = true := by decide +kernel
theorem c_ft_A_6_alu : ballNear64 28296951008113761 16 (some (Ival.Ball.divNat 2048 (Ival.Ball.mulInt 1 (Ival.Ball.piB 80)))) = true := by decide +kernel
theorem c_ft_A_6_post : ballLeRat 53027 5000000000000000 (Ival.Ball.expB' 80 28 (Ival.Ball.divNat 16777216 (Ival.Ball.mulInt (-138650625) (Ival.Ball.piB 80)))) = true := by decide +kernel
theorem c_ev_A_7_e0 : ballNear64 17905458043965489076 16 (Ival.Ball.expB' 80 28 (Ival.Ball.divNat 2097152 (Ival.Ball.mulInt (-19881) (Ival.Ball.piB 80)))) = true := by decide +kernel
theorem c_ev_A_7_d0 : ballNear64 18442841220691912031 16 (Ival.Ball.expB' 80 28 (Ival.Ball.divNat 8388608 (Ival.Ball.mulInt (-565) (Ival.Ball.piB 80)))) = true := by decide +kernel
theorem c_ev_A_7_w : ballNear64 18446730256844116699 16 (Ival.Ball.expB' 80 28 (Ival.Ball.divNat 4194304 (Ival.Ball.mulInt (-1) (Ival.Ball.piB 80)))) = true := by decide +kernel
theorem c_ev_A_7_al : ballNear64 (-6908435304715) 16 (some (Ival.Ball.divNat 8388608 (Ival.Ball.mulInt (-1) (Ival.Ball.piB 80)))) = true := by decide +kernel
theorem c_ev_A_7_tb : ballNear64 (-3454217652358) 16 (some (Ival.Ball.divNat 16777216 (Ival.Ball.mulInt (-1) (Ival.Ball.piB 80)))) = true := by decide +kernel
theorem c_ev_A_7_eylo : ballLeRat 245117 250000 (Ival.Ball.expB' 80 28 (Ival.Ball.divNat 33554432 (Ival.Ball.mulInt (-316969) (Ival.Ball.piB 80)))) = true := by decide +kernel
theorem c_ft_A_7_alu : ballNear64 28296951008113761 16 (some (Ival.Ball.divNat 2048 (Ival.Ball.mulInt 1 (Ival.Ball.piB 80)))) = true := by decide +kernel
theorem c_ft_A_7_post : ballLeRat 11451 100000000000000 (Ival.Ball.expB' 80 28 (Ival.Ball.divNat 33554432 (Ival.Ball.mulInt (-251888641) (Ival.Ball.piB 80)))) = true := by decide +kernel
theorem c_ev_A_8_e0 : ballNear64 18174086003416386544 16 (Ival.Ball.expB' 80 28 (Ival.Ball.divNat 4194304 (Ival.Ball.mulInt (-19881) (Ival.Ball.piB 80)))) = true := by decide +kernel
theorem c_ev_A_8_d0 : ballNear64 18444792543971991257 16 (Ival.Ball.expB' 80 28 (Ival.Ball.divNat 16777216 (Ival.Ball.mulInt (-565) (Ival.Ball.piB 80)))) = true := by decide +kernel
theorem c_ev_A_8_w : ballNear64 18446737165275540529 16 (Ival.Ball.expB' 80 28 (Ival.Ball.divNat 8388608 (Ival.Ball.mulInt (-1) (Ival.Ball.piB 80)))) = true := by decide +kernel
theorem c_ev_A_8_al : ballNear64 (-3454217652358) 16 (some (Ival.Ball.divNat 16777216 (Ival.Ball.mulInt (-1) (Ival.Ball.piB 80)))) = true := by decide +kernel
theorem c_ev_A_8_tb : ballNear64 (-1727108826179) 16 (some (Ival.Ball.divNat 33554432 (Ival.Ball.mulInt (-1) (Ival.Ball.piB 80)))) = true := by decide +kernel
theorem c_ev_A_8_eylo : ballLeRat 7961 8000 (Ival.Ball.expB' 80 28 (Ival.Ball.divNat 67108864 (Ival.Ball.mulInt (-316969) (Ival.Ball.piB 80)))) = true := by decide +kernel
theorem c_ft_A_8_alu : ballNear64 14148475504056881 16 (some (Ival.Ball.divNat 4096 (Ival.Ball.mulInt 1 (Ival.Ball.piB 80)))) = true := by decide +kernel
theorem c_ev_A_9_e0 : ballNear64 18309907516932163312 16 (Ival.Ball.expB' 80 28 (Ival.Ball.divNat 8388608 (Ival.Ball.mulInt (-19881) (Ival.Ball.piB 80)))) = true := by decide +kernel
theorem c_ev_A_9_d0 : ballNear64 18445768283032221099 16 (Ival.Ball.expB' 80 28 (Ival.Ball.divNat 33554432 (Ival.Ball.mulInt (-565) (Ival.Ball.piB 80)))) = true := by decide +kernel
theorem c_ev_A_9_w : ballNear64 18446740619492222666 16 (Ival.Ball.expB' 80 28 (Ival.Ball.divNat 16777216 (Ival.Ball.mulInt (-1) (Ival.Ball.piB 80)))) = true := by decide +kernel
theorem c_ev_A_9_al : ballNear64 (-1727108826179) 16 (some (Ival.Ball.divNat 33554432 (Ival.Ball.mulInt (-1) (Ival.Ball.piB 80)))) = true := by decide +kernel
theorem c_ev_A_9_tb : ballNear64 (-863554413089) 16 (some (Ival.Ball.divNat 67108864 (Ival.Ball.mulInt (-1) (Ival.Ball.piB 80)))) = true := by decide +kernel
theorem c_ev_A_9_eylo : ballLeRat 20051 20000 (Ival.Ball.expB' 80 28 (Ival.Ball.divNat 134217728 (Ival.Ball.mulInt (-316969) (Ival.Ball.piB 80)))) = true := by decide +kernel
theorem c_ft_A_9_alu : ballNear64 7074237752028440 16 (some (Ival.Ball.divNat 8192 (Ival.Ball.mulInt 1 (Ival.Ball.piB 80)))) = true := by decide +kernel
theorem c_ev_A_10_e0 : ballNear64 18378198442125342205 16 (Ival.Ball.expB' 80 28 (Ival.Ball.divNat 16777216 (Ival.Ball.mulInt (-19881) (Ival.Ball.piB 80)))) = true := by decide +kernel
theorem c_ev_A_10_d0 : ballNear64 18446256171918578116 16 (Ival.Ball.expB' 80 28 (Ival.Ball.divNat 67108864 (Ival.Ball.mulInt (-565) (Ival.Ball.piB 80)))) = true := by decide +kernel
theorem c_ev_A_10_w : ballNear64 18446742346600806289 16 (Ival.Ball.expB' 80 28 (Ival.Ball.divNat 33554432 (Ival.Ball.mulInt (-1) (Ival.Ball.piB 80)))) = true := by decide +kernel
theorem c_ev_A_10_al : ballNear64 (-863554413089) 16 (some (Ival.Ball.divNat 67108864 (Ival.Ball.mulInt (-1) (Ival.Ball.piB 80)))) = true := by decide +kernel
theorem c_ev_A_10_tb : ballNear64 (-431777206545) 16 (some (Ival.Ball.divNat 134217728 (Ival.Ball.mulInt (-1) (Ival.Ball.piB 80)))) = true := by decide +kernel
theorem c_ev_A_10_eylo : ballLeRat 25157 25000 (Ival.Ball.expB' 80 28 (Ival.Ball.divNat 268435456 (Ival.Ball.mulInt (-316969) (Ival.Ball.piB 80)))) = true := by decide +kernel
theorem c_ft_A_10_alu : ballNear64 3537118876014220 16 (some (Ival.Ball.divNat 16384 (Ival.Ball.mulInt 1 (Ival.Ball.piB 80)))) = true := by decide +kernel
theorem c_ev_A_11_e0 : ballNear64 18412439360327402589 16 (Ival.Ball.expB' 80 28 (Ival.Ball.divNat 33554432 (Ival.Ball.mulInt (-19881) (Ival.Ball.piB 80)))) = true := by decide +kernel
theorem c_ev_A_11_d0 : ballNear64 18446500121200966473 16 (Ival.Ball.expB' 80 28 (Ival.Ball.divNat 134217728 (Ival.Ball.mulInt (-565) (Ival.Ball.piB 80)))) = true := by decide +kernel
theorem c_ev_A_11_w : ballNear64 18446743210155158740 16 (Ival.Ball.expB' 80 28 (Ival.Ball.divNat 67108864 (Ival.Ball.mulInt (-1) (Ival.Ball.piB 80)))) = true := by decide +kernel
theorem c_ev_A_11_al : ballNear64 (-431777206545) 16 (some (Ival.Ball.divNat 134217728 (Ival.Ball.mulInt (-1) (Ival.Ball.piB 80)))) = true := by decide +kernel
theorem c_ev_A_11_tb : ballNear64 (-215888603272) 16 (some (Ival.Ball.divNat 268435456 (Ival.Ball.mulInt (-1) (Ival.Ball.piB 80)))) = true := by decide +kernel
theorem c_ev_A_11_eylo : ballLeRat 50407 50000 (Ival.Ball.expB' 80 28 (Ival.Ball.divNat 536870912 (Ival.Ball.mulInt (-316969) (Ival.Ball.piB 80)))) = true := by decide +kernel
theorem c_ft_A_11_alu : ballNear64 1768559438007110 16 (some (Ival.Ball.divNat 32768 (Ival.Ball.mulInt 1 (Ival.Ball.piB 80)))) = true := by decide +kernel
theorem c_omSp_B_9 : ballLeRat 1 100000000000000000000 (Ival.Ball.expB' 80 28 (Ival.Ball.divNat 128 (Ival.Ball.mulInt (-588289) (Ival.Ball.piB 80)))) = true := by decide +kernel
theorem c_omSp_B_10 : ballLeRat 1 100000000000000000000 (Ival.Ball.expB' 80 28 (Ival.Ball.divNat 64 (Ival.Ball.mulInt (-2765569) (Ival.Ball.piB 80)))) = true := by decide +kernel
theorem c_omSp_B_11 : ballLeRat 1 100000000000000000000 (Ival.Ball.expB' 80 28 (Ival.Ball.divNat 32 (Ival.Ball.mulInt (-3441025) (Ival.Ball.piB 80)))) = true := by decide +kernel
theorem c_omFt_B_0 : ballLeRat 1 100000000000000000000 (Ival.Ball.expB' 80 28 (Ival.Ball.divNat 4096 (Ival.Ball.mulInt (-4190209) (Ival.Ball.piB 80)))) = true := by decide +kernel
theorem c_omFt_B_1 : ballLeRat 1 100000000000000000000 (Ival.Ball.expB' 80 28 (Ival.Ball.divNat 8192 (Ival.Ball.mulInt (-4190209) (Ival.Ball.piB 80)))) = true := by decide +kernel
theorem c_omFt_B_2 : ballLeRat 1 100000000000000000000 (Ival.Ball.expB' 80 28 (Ival.Ball.divNat 16384 (Ival.Ball.mulInt (-4190209) (Ival.Ball.piB 80)))) = true := by decide +kernel
theorem c_omFt_B_3 : ballLeRat 1 100000000000000000000 (Ival.Ball.expB' 80 28 (Ival.Ball.divNat 32768 (Ival.Ball.mulInt (-4190209) (Ival.Ball.piB 80)))) = true := by decide +kernel
theorem c_omFt_B_4 : ballLeRat 1 100000000000000000000 (Ival.Ball.expB' 80 28 (Ival.Ball.divNat 65536 (Ival.Ball.mulInt (-4190209) (Ival.Ball.piB 80)))) = true := by decide +kernel
theorem c_omFt_B_5 : ballLeRat 1 100000000000000000000 (Ival.Ball.expB' 80 28 (Ival.Ball.divNat 131072 (Ival.Ball.mulInt (-4190209) (Ival.Ball.piB 80)))) = true := by decide +kernel
theorem c_omFt_B_6 : ballLeRat 1 100000000000000000000 (Ival.Ball.expB' 80 28 (Ival.Ball.divNat 262144 (Ival.Ball.mulInt (-4190209) (Ival.Ball.piB 80)))) = true := by decide +kernel
theorem c_omFt_B_7 : ballLeRat 9971 400000000000000 (Ival.Ball.expB' 80 28 (Ival.Ball.divNat 524288 (Ival.Ball.mulInt (-4190209) (Ival.Ball.piB 80)))) = true := by decide +kernel
theorem c_sp_B_0_d0 : ballNear64 18443207293928888494 16 (Ival.Ball.expB' 80 28 (Ival.Ball.divNat 16384 (Ival.Ball.mulInt (-1) (Ival.Ball.piB 80)))) = true := by decide +kernel
theorem c_sp_B_0_w : ballNear64 18439671192252240200 16 (Ival.Ball.expB' 80 28 (Ival.Ball.divNat 8192 (Ival.Ball.mulInt (-1) (Ival.Ball.piB 80)))) = true := by decide +kernel
theorem c_sp_B_0_al : ballNear64 (-3537118876014220) 16 (some (Ival.Ball.divNat 16384 (Ival.Ball.mulInt (-1) (Ival.Ball.piB 80)))) = true := by decide +kernel
theorem c_sp_B_0_tb : ballNear64 (-1768559438007110) 16 (some (Ival.Ball.divNat 32768 (Ival.Ball.mulInt (-1) (Ival.Ball.piB 80)))) = true := by decide +kernel
theorem c_sp_B_0_tail : ballLeRat 297449 10000000000000000 (Ival.Ball.expB' 80 28 (Ival.Ball.divNat 65536 (Ival.Ball.mulInt (-514089) (Ival.Ball.piB 80)))) = true := by decide +kernel
theorem c_sp_B_0_post : ballLeRat 1 100000000000000000000 (Ival.Ball.expB' 80 28 (Ival.Ball.divNat 65536 (Ival.Ball.mulInt (-1046529) (Ival.Ball.piB 80)))) = true := by decide +kernel
theorem c_sp_B_1_d0 : ballNear64 18439671192252240200 16 (Ival.Ball.expB' 80 28 (Ival.Ball.divNat 8192 (Ival.Ball.mulInt (-1) (Ival.Ball.piB 80)))) = true := by decide +kernel
theorem c_sp_B_1_w : ballNear64 18432601022690963623 16 (Ival.Ball.expB' 80 28 (Ival.Ball.divNat 4096 (Ival.Ball.mulInt (-1) (Ival.Ball.piB 80)))) = true := by decide +kernel
theorem c_sp_B_1_al : ballNear64 (-7074237752028440) 16 (some (Ival.Ball.divNat 8192 (Ival.Ball.mulInt (-1) (Ival.Ball.piB 80)))) = true := by decide +kernel
theorem c_sp_B_1_tb : ballNear64 (-3537118876014220) 16 (some (Ival.Ball.divNat 16384 (Ival.Ball.mulInt (-1) (Ival.Ball.piB 80)))) = true := by decide +kernel
theorem c_sp_B_1_tail : ballLeRat 25153 1250000000000000 (Ival.Ball.expB' 80 28 (Ival.Ball.divNat 32768 (Ival.Ball.mulInt (-261121) (Ival.Ball.piB 80)))) = true := by decide +kernel
theorem c_sp_B_2_d0 : ballNear64 18432601022690963623 16 (Ival.Ball.expB' 80 28 (Ival.Ball.divNat 4096 (Ival.Ball.mulInt (-1) (Ival.Ball.piB 80)))) = true := by decide +kernel
theorem c_sp_B_2_w : ballNear64 18418468815097714819 16 (Ival.Ball.expB' 80 28 (Ival.Ball.divNat 2048 (Ival.Ball.mulInt (-1) (Ival.Ball.piB 80)))) = true := by decide +kernel
theorem c_sp_B_2_al : ballNear64 (-14148475504056881) 16 (some (Ival.Ball.divNat 4096 (Ival.Ball.mulInt (-1) (Ival.Ball.piB 80)))) = true := by decide +kernel
theorem c_sp_B_2_tb : ballNear64 (-7074237752028440) 16 (some (Ival.Ball.divNat 8192 (Ival.Ball.mulInt (-1) (Ival.Ball.piB 80)))) = true := by decide +kernel
theorem c_sp_B_2_tail : ballLeRat 103533 20000000000000000 (Ival.Ball.expB' 80 28 (Ival.Ball.divNat 16384 (Ival.Ball.mulInt (-137641) (Ival.Ball.piB 80)))) = true := by decide +kernel
theorem c_sp_B_3_d0 : ballNear64 18418468815097714819 16 (Ival.Ball.expB' 80 28 (Ival.Ball.divNat 2048 (Ival.Ball.mulInt (-1) (Ival.Ball.piB 80)))) = true := by decide +kernel
theorem c_sp_B_3_w : ballNear64 18390236896939151057 16 (Ival.Ball.expB' 80 28 (Ival.Ball.divNat 1024 (Ival.Ball.mulInt (-1) (Ival.Ball.piB 80)))) = true := by decide +kernel
theorem c_sp_B_3_al : ballNear64 (-28296951008113761) 16 (some (Ival.Ball.divNat 2048 (Ival.Ball.mulInt (-1) (Ival.Ball.piB 80)))) = true := by decide +kernel
theorem c_sp_B_3_tb : ballNear64 (-14148475504056881) 16 (some (Ival.Ball.divNat 4096 (Ival.Ball.mulInt (-1) (Ival.Ball.piB 80)))) = true := by decide +kernel
theorem c_sp_B_3_tail : ballLeRat 151043 50000000000000000 (Ival.Ball.expB' 80 28 (Ival.Ball.divNat 8192 (Ival.Ball.mulInt (-70225) (Ival.Ball.piB 80)))) = true := by decide +kernel
theorem c_sp_B_4_d0 : ballNear64 18390236896939151057 16 (Ival.Ball.expB' 80 28 (Ival.Ball.divNat 1024 (Ival.Ball.mulInt (-1) (Ival.Ball.piB 80)))) = true := by decide +kernel
theorem c_sp_B_4_w : ballNear64 18333902816353844326 16 (Ival.Ball.expB' 80 28 (Ival.Ball.divNat 512 (Ival.Ball.mulInt (-1) (Ival.Ball.piB 80)))) = true := by decide +kernel
theorem c_sp_B_4_al : ballNear64 (-56593902016227522) 16 (some (Ival.Ball.divNat 1024 (Ival.Ball.mulInt (-1) (Ival.Ball.piB 80)))) = true := by decide +kernel
theorem c_sp_B_4_tb : ballNear64 (-28296951008113761) 16 (some (Ival.Ball.divNat 2048 (Ival.Ball.mulInt (-1) (Ival.Ball.piB 80)))) = true := by decide +kernel
theorem c_sp_B_4_tail : ballLeRat 94713 50000000000000000 (Ival.Ball.expB' 80 28 (Ival.Ball.divNat 4096 (Ival.Ball.mulInt (-35721) (Ival.Ball.piB 80)))) = true := by decide +kernel
theorem c_sp_B_5_d0 : ballNear64 18333902816353844326 16 (Ival.Ball.expB' 80 28 (Ival.Ball.divNat 512 (Ival.Ball.mulInt (-1) (Ival.Ball.piB 80)))) = true := by decide +kernel
theorem c_sp_B_5_w : ballNear64 18221751824408159412 16 (Ival.Ball.expB' 80 28 (Ival.Ball.divNat 256 (Ival.Ball.mulInt (-1) (Ival.Ball.piB 80)))) = true := by decide +kernel
theorem c_sp_B_5_al : ballNear64 (-113187804032455044) 16 (some (Ival.Ball.divNat 512 (Ival.Ball.mulInt (-1) (Ival.Ball.piB 80)))) = true := by decide +kernel
theorem c_sp_B_5_tb : ballNear64 (-56593902016227522) 16 (some (Ival.Ball.divNat 1024 (Ival.Ball.mulInt (-1) (Ival.Ball.piB 80)))) = true := by decide +kernel
theorem c_sp_B_5_tail : ballLeRat 470107 1000000000000000000 (Ival.Ball.expB' 80 28 (Ival.Ball.divNat 2048 (Ival.Ball.mulInt (-18769) (Ival.Ball.piB 80)))) = true := by decide +kernel
theorem c_sp_B_6_d0 : ballNear64 18221751824408159412 16 (Ival.Ball.expB' 80 28 (Ival.Ball.divNat 256 (Ival.Ball.mulInt (-1) (Ival.Ball.piB 80)))) = true := by decide +kernel
theorem c_sp_B_6_w : ballNear64 17999503772784331673 16 (Ival.Ball.expB' 80 28 (Ival.Ball.divNat 128 (Ival.Ball.mulInt (-1) (Ival.Ball.piB 80)))) = true := by decide +kernel
theorem c_sp_B_6_al : ballNear64 (-226375608064910089) 16 (some (Ival.Ball.divNat 256 (Ival.Ball.mulInt (-1) (Ival.Ball.piB 80)))) = true := by decide +kernel
theorem c_sp_B_6_tb : ballNear64 (-113187804032455044) 16 (some (Ival.Ball.divNat 512 (Ival.Ball.mulInt (-1) (Ival.Ball.piB 80)))) = true := by decide +kernel
theorem c_sp_B_6_tail : ballLeRat 35411 25000000000000000 (Ival.Ball.expB' 80 28 (Ival.Ball.divNat 1024 (Ival.Ball.mulInt (-9025) (Ival.Ball.piB 80)))) = true := by decide +kernel
theorem c_sp_B_7_d0 : ballNear64 17999503772784331673 16 (Ival.Ball.expB' 80 28 (Ival.Ball.divNat 128 (Ival.Ball.mulInt (-1) (Ival.Ball.piB 80)))) = true := by decide +kernel
theorem c_sp_B_7_w : ballNear64 17563106788488454300 16 (Ival.Ball.expB' 80 28 (Ival.Ball.divNat 64 (Ival.Ball.mulInt (-1) (Ival.Ball.piB 80)))) = true := by decide +kernel
theorem c_sp_B_7_al : ballNear64 (-452751216129820178) 16 (some (Ival.Ball.divNat 128 (Ival.Ball.mulInt (-1) (Ival.Ball.piB 80)))) = true := by decide +kernel
theorem c_sp_B_7_tb : ballNear64 (-226375608064910089) 16 (some (Ival.Ball.divNat 256 (Ival.Ball.mulInt (-1) (Ival.Ball.piB 80)))) = true := by decide +kernel
theorem c_sp_B_7_tail : ballLeRat 163613 100000000000000000 (Ival.Ball.expB' 80 28 (Ival.Ball.divNat 512 (Ival.Ball.mulInt (-4489) (Ival.Ball.piB 80)))) = true := by decide +kernel
theorem c_sp_B_8_d0 : ballNear64 17563106788488454300 16 (Ival.Ball.expB' 80 28 (Ival.Ball.divNat 64 (Ival.Ball.mulInt (-1) (Ival.Ball.piB 80)))) = true := by decide +kernel
theorem c_sp_B_8_w : ballNear64 16721797561200666447 16 (Ival.Ball.expB' 80 28 (Ival.Ball.divNat 32 (Ival.Ball.mulInt (-1) (Ival.Ball.piB 80)))) = true := by decide +kernel
theorem c_sp_B_8_al : ballNear64 (-905502432259640355) 16 (some (Ival.Ball.divNat 64 (Ival.Ball.mulInt (-1) (Ival.Ball.piB 80)))) = true := by decide +kernel
theorem c_sp_B_8_tb : ballNear64 (-452751216129820178) 16 (some (Ival.Ball.divNat 128 (Ival.Ball.mulInt (-1) (Ival.Ball.piB 80)))) = true := by decide +kernel
theorem c_sp_B_8_tail : ballLeRat 119869 500000000000000000 (Ival.Ball.expB' 80 28 (Ival.Ball.divNat 256 (Ival.Ball.mulInt (-2401) (Ival.Ball.piB 80)))) = true := by decide +kernel
theorem c_sp_B_8_post : ballLeRat 1 100000000000000000000 (Ival.Ball.expB' 80 28 (Ival.Ball.divNat 256 (Ival.Ball.mulInt (-261121) (Ival.Ball.piB 80)))) = true := by decide +kernel
theorem c_ev_B_8_e0 : ballNear64 64330111942395 16 (Ival.Ball.expB' 80 28 (Ival.Ball.divNat 1 (Ival.Ball.mulInt (-4) (Ival.Ball.piB 80)))) = true := by decide +kernel
theorem c_ev_B_8_d0 : ballNear64 17999288063975487833 16 (Ival.Ball.expB' 80 28 (Ival.Ball.divNat 262144 (Ival.Ball.mulInt (-2049) (Ival.Ball.piB 80)))) = true := by decide +kernel
theorem c_ev_B_8_w : ballNear64 18446301939148711021 16 (Ival.Ball.expB' 80 28 (Ival.Ball.divNat 131072 (Ival.Ball.mulInt (-1) (Ival.Ball.piB 80)))) = true := by decide +kernel
theorem c_ev_B_8_al : ballNear64 (-221069929750889) 16 (some (Ival.Ball.divNat 262144 (Ival.Ball.mulInt (-1) (Ival.Ball.piB 80)))) = true := by decide +kernel
theorem c_ev_B_8_tb : ballNear64 (-110534964875444) 16 (some (Ival.Ball.divNat 524288 (Ival.Ball.mulInt (-1) (Ival.Ball.piB 80)))) = true := by decide +kernel
theorem c_ev_B_8_eylo : ballLeRat 356571 100000000000 (Ival.Ball.expB' 80 28 (Ival.Ball.divNat 1048576 (Ival.Ball.mulInt (-4190209) (Ival.Ball.piB 80)))) = true := by decide +kernel
theorem c_ft_B_8_alu : ballNear64 113187804032455044 16 (some (Ival.Ball.divNat 512 (Ival.Ball.mulInt 1 (Ival.Ball.piB 80)))) = true := by decide +kernel
theorem c_ft_B_8_post : ballLeRat 13383 12500000000000000 (Ival.Ball.expB' 80 28 (Ival.Ball.divNat 1048576 (Ival.Ball.mulInt (-9431041) (Ival.Ball.piB 80)))) = true := by decide +kernel
theorem c_ev_B_9_e0 : ballNear64 34448238144126319 16 (Ival.Ball.expB' 80 28 (Ival.Ball.divNat 1 (Ival.Ball.mulInt (-2) (Ival.Ball.piB 80)))) = true := by decide +kernel
theorem c_ev_B_9_d0 : ballNear64 18221642637949271859 16 (Ival.Ball.expB' 80 28 (Ival.Ball.divNat 524288 (Ival.Ball.mulInt (-2049) (Ival.Ball.piB 80)))) = true := by decide +kernel
theorem c_ev_B_9_w : ballNear64 18446523005104471314 16 (Ival.Ball.expB' 80 28 (Ival.Ball.divNat 262144 (Ival.Ball.mulInt (-1) (Ival.Ball.piB 80)))) = true := by decide +kernel
theorem c_ev_B_9_al : ballNear64 (-110534964875444) 16 (some (Ival.Ball.divNat 524288 (Ival.Ball.mulInt (-1) (Ival.Ball.piB 80)))) = true := by decide +kernel
theorem c_ev_B_9_tb : ballNear64 (-55267482437722) 16 (some (Ival.Ball.divNat 1048576 (Ival.Ball.mulInt (-1) (Ival.Ball.piB 80)))) = true := by decide +kernel
theorem c_ev_B_9_eylo : ballLeRat 94887 50000000 (Ival.Ball.expB' 80 28 (Ival.Ball.divNat 2097152 (Ival.Ball.mulInt (-4190209) (Ival.Ball.piB 80)))) = true := by decide +kernel
theorem c_ft_B_9_alu : ballNear64 56593902016227522 16 (some (Ival.Ball.divNat 1024 (Ival.Ball.mulInt 1 (Ival.Ball.piB 80)))) = true := by decide +kernel
theorem c_ft_B_9_post : ballLeRat 61559 2500000000000000 (Ival.Ball.expB' 80 28 (Ival.Ball.divNat 2097152 (Ival.Ball.mulInt (-16769025) (Ival.Ball.piB 80)))) = true := by decide +kernel
theorem c_ev_B_10_e0 : ballNear64 797156090634009705 16 (Ival.Ball.expB' 80 28 (Ival.Ball.divNat 1 (Ival.Ball.mulInt (-1) (Ival.Ball.piB 80)))) = true := by decide +kernel
theorem c_ev_B_10_d0 : ballNear64 18333847887032444001 16 (Ival.Ball.expB' 80 28 (Ival.Ball.divNat 1048576 (Ival.Ball.mulInt (-2049) (Ival.Ball.piB 80)))) = true := by decide +kernel
theorem c_ev_B_10_w : ballNear64 18446633539075844480 16 (Ival.Ball.expB' 80 28 (Ival.Ball.divNat 524288 (Ival.Ball.mulInt (-1) (Ival.Ball.piB 80)))) = true := by decide +kernel
theorem c_ev_B_10_al : ballNear64 (-55267482437722) 16 (some (Ival.Ball.divNat 1048576 (Ival.Ball.mulInt (-1) (Ival.Ball.piB 80)))) = true := by decide +kernel
theorem c_ev_B_10_tb : ballNear64 (-27633741218861) 16 (some (Ival.Ball.divNat 2097152 (Ival.Ball.mulInt (-1) (Ival.Ball.piB 80)))) = true := by decide +kernel
theorem c_ev_B_10_eylo : ballLeRat 437803 10000000 (Ival.Ball.expB' 80 28 (Ival.Ball.divNat 4194304 (Ival.Ball.mulInt (-4190209) (Ival.Ball.piB 80)))) = true := by decide +kernel
theorem c_ft_B_10_alu : ballNear64 28296951008113761 16 (some (Ival.Ball.divNat 2048 (Ival.Ball.mulInt 1 (Ival.Ball.piB 80)))) = true := by decide +kernel
theorem c_ft_B_10_post : ballLeRat 969613 10000000000000000 (Ival.Ball.expB' 80 28 (Ival.Ball.divNat 4194304 (Ival.Ball.mulInt (-31708161) (Ival.Ball.piB 80)))) = true := by decide +kernel
theorem c_ev_B_11_e0 : ballNear64 3834701343093669495 16 (Ival.Ball.expB' 80 28 (Ival.Ball.divNat 2 (Ival.Ball.mulInt (-1) (Ival.Ball.piB 80)))) = true := by decide +kernel
theorem c_ev_B_11_d0 : ballNear64 18390209347867906241 16 (Ival.Ball.expB' 80 28 (Ival.Ball.divNat 2097152 (Ival.Ball.mulInt (-2049) (Ival.Ball.piB 80)))) = true := by decide +kernel
theorem c_ev_B_11_w : ballNear64 18446688806309906054 16 (Ival.Ball.expB' 80 28 (Ival.Ball.divNat 1048576 (Ival.Ball.mulInt (-1) (Ival.Ball.piB 80)))) = true := by decide +kernel
theorem c_ev_B_11_al : ballNear64 (-27633741218861) 16 (some (Ival.Ball.divNat 2097152 (Ival.Ball.mulInt (-1) (Ival.Ball.piB 80)))) = true := by decide +kernel
theorem c_ev_B_11_tb : ballNear64 (-13816870609431) 16 (some (Ival.Ball.divNat 4194304 (Ival.Ball.mulInt (-1) (Ival.Ball.piB 80)))) = true := by decide +kernel
theorem c_ev_B_11_eylo : ballLeRat 105141 500000 (Ival.Ball.expB' 80 28 (Ival.Ball.divNat 8388608 (Ival.Ball.mulInt (-4190209) (Ival.Ball.piB 80)))) = true := by decide +kernel
theorem c_ft_B_11_alu : ballNear64 14148475504056881 16 (some (Ival.Ball.divNat 4096 (Ival.Ball.mulInt 1 (Ival.Ball.piB 80)))) = true := by decide +kernel
theorem c_ft_B_11_post : ballLeRat 256583 500000000000000 (Ival.Ball.expB' 80 28 (Ival.Ball.divNat 8388608 (Ival.Ball.mulInt (-58967041) (Ival.Ball.piB 80)))) = true := by decide +kernel
theorem c_omSp_C_0 : ballLeRat 1 100000000000000000000 (Ival.Ball.expB' 80 28 (Ival.Ball.divNat 16384 (Ival.Ball.mulInt (-1046529) (Ival.Ball.piB 80)))) = true := by decide +kernel
theorem c_omSp_C_7 : ballLeRat 1 100000000000000000000 (Ival.Ball.expB' 80 28 (Ival.Ball.divNat 128 (Ival.Ball.mulInt (-65025) (Ival.Ball.piB 80)))) = true := by decide +kernel
theorem c_omSp_C_8 : ballLeRat 1 100000000000000000000 (Ival.Ball.expB' 80 28 (Ival.Ball.divNat 64 (Ival.Ball.mulInt (-6548481) (Ival.Ball.piB 80)))) = true := by decide +kernel
theorem c_omSp_C_9 : ballLeRat 1 100000000000000000000 (Ival.Ball.expB' 80 28 (Ival.Ball.divNat 32 (Ival.Ball.mulInt (-11937025) (Ival.Ball.piB 80)))) = true := by decide +kernel
theorem c_omSp_C_10 : ballLeRat 1 100000000000000000000 (Ival.Ball.expB' 80 28 (Ival.Ball.divNat 16 (Ival.Ball.mulInt (-15233409) (Ival.Ball.piB 80)))) = true := by decide +kernel
theorem c_omSp_C_11 : ballLeRat 1 100000000000000000000 (Ival.Ball.expB' 80 28 (Ival.Ball.divNat 8 (Ival.Ball.mulInt (-15992001) (Ival.Ball.piB 80)))) = true := by decide +kernel
theorem c_omFt_C_0 : ballLeRat 1 100000000000000000000 (Ival.Ball.expB' 80 28 (Ival.Ball.divNat 1024 (Ival.Ball.mulInt (-16769025) (Ival.Ball.piB 80)))) = true := by decide +kernel
theorem c_omFt_C_1 : ballLeRat 1 100000000000000000000 (Ival.Ball.expB' 80 28 (Ival.Ball.divNat 2048 (Ival.Ball.mulInt (-16769025) (Ival.Ball.piB 80)))) = true := by decide +kernel
theorem c_omFt_C_2 : ballLeRat 1 100000000000000000000 (Ival.Ball.expB' 80 28 (Ival.Ball.divNat 4096 (Ival.Ball.mulInt (-16769025) (Ival.Ball.piB 80)))) = true := by decide +kernel
theorem c_omFt_C_3 : ballLeRat 1 100000000000000000000 (Ival.Ball.expB' 80 28 (Ival.Ball.divNat 8192 (Ival.Ball.mulInt (-16769025) (Ival.Ball.piB 80)))) = true := by decide +kernel
theorem c_omFt_C_4 : ballLeRat 1 100000000000000000000 (Ival.Ball.expB' 80 28 (Ival.Ball.divNat 16384 (Ival.Ball.mulInt (-16769025) (Ival.Ball.piB 80)))) = true := by decide +kernel
theorem c_omFt_C_5 : ballLeRat 1 100000000000000000000 (Ival.Ball.expB' 80 28 (Ival.Ball.divNat 32768 (Ival.Ball.mulInt (-16769025) (Ival.Ball.piB 80)))) = true := by decide +kernel
theorem c_omFt_C_6 : ballLeRat 1 100000000000000000000 (Ival.Ball.expB' 80 28 (Ival.Ball.divNat 65536 (Ival.Ball.mulInt (-16769025) (Ival.Ball.piB 80)))) = true := by decide +kernel
theorem c_omFt_C_7 : ballLeRat 1 100000000000000000000 (Ival.Ball.expB' 80 28 (Ival.Ball.divNat 131072 (Ival.Ball.mulInt (-16769025) (Ival.Ball.piB 80)))) = true := by decide +kernel
theorem c_omFt_C_8 : ballLeRat 1 100000000000000000000 (Ival.Ball.expB' 80 28 (Ival.Ball.divNat 262144 (Ival.Ball.mulInt (-16769025) (Ival.Ball.piB 80)))) = true := by decide +kernel
theorem c_omFt_C_9 : ballLeRat 1 100000000000000000000 (Ival.Ball.expB' 80 28 (Ival.Ball.divNat 524288 (Ival.Ball.mulInt (-16769025) (Ival.Ball.piB 80)))) = true := by decide +kernel
theorem c_omFt_C_10 : ballLeRat 1 100000000000000000000 (Ival.Ball.expB' 80 28 (Ival.Ball.divNat 1048576 (Ival.Ball.mulInt (-16769025) (Ival.Ball.piB 80)))) = true := by decide +kernel
theorem c_omFt_C_11 : ballLeRat 61559 2500000000000000 (Ival.Ball.expB' 80 28 (Ival.Ball.divNat 2097152 (Ival.Ball.mulInt (-16769025) (Ival.Ball.piB 80)))) = true := by decide +kernel
theorem c_sp_C_1_d0 : ballNear64 18418468815097714819 16 (Ival.Ball.expB' 80 28 (Ival.Ball.divNat 2048 (Ival.Ball.mulInt (-1) (Ival.Ball.piB 80)))) = true := by decide +kernel
theorem c_sp_C_1_w : ballNear64 18390236896939151057 16 (Ival.Ball.expB' 80 28 (Ival.Ball.divNat 1024 (Ival.Ball.mulInt (-1) (Ival.Ball.piB 80)))) = true := by decide +kernel
theorem c_sp_C_1_al : ballNear64 (-28296951008113761) 16 (some (Ival.Ball.divNat 2048 (Ival.Ball.mulInt (-1) (Ival.Ball.piB 80)))) = true := by decide +kernel
theorem c_sp_C_1_tb : ballNear64 (-14148475504056881) 16 (some (Ival.Ball.divNat 4096 (Ival.Ball.mulInt (-1) (Ival.Ball.piB 80)))) = true := by decide +kernel
theorem c_sp_C_1_tail : ballLeRat 74923 5000000000000000 (Ival.Ball.expB' 80 28 (Ival.Ball.divNat 8192 (Ival.Ball.mulInt (-66049) (Ival.Ball.piB 80)))) = true := by decide +kernel
theorem c_sp_C_1_post : ballLeRat 1 100000000000000000000 (Ival.Ball.expB' 80 28 (Ival.Ball.divNat 8192 (Ival.Ball.mulInt (-261121) (Ival.Ball.piB 80)))) = true := by decide +kernel
theorem c_sp_C_2_d0 : ballNear64 18390236896939151057 16 (Ival.Ball.expB' 80 28 (Ival.Ball.divNat 1024 (Ival.Ball.mulInt (-1) (Ival.Ball.piB 80)))) = true := by decide +kernel
theorem c_sp_C_2_w : ballNear64 18333902816353844326 16 (Ival.Ball.expB' 80 28 (Ival.Ball.divNat 512 (Ival.Ball.mulInt (-1) (Ival.Ball.piB 80)))) = true := by decide +kernel
theorem c_sp_C_2_al : ballNear64 (-56593902016227522) 16 (some (Ival.Ball.divNat 1024 (Ival.Ball.mulInt (-1) (Ival.Ball.piB 80)))) = true := by decide +kernel
theorem c_sp_C_2_tb : ballNear64 (-28296951008113761) 16 (some (Ival.Ball.divNat 2048 (Ival.Ball.mulInt (-1) (Ival.Ball.piB 80)))) = true := by decide +kernel
theorem c_sp_C_2_tail : ballLeRat 337233 100000000000000000 (Ival.Ball.expB' 80 28 (Ival.Ball.divNat 4096 (Ival.Ball.mulInt (-34969) (Ival.Ball.piB 80)))) = true := by decide +kernel
theorem c_sp_C_2_post : ballLeRat 1 100000000000000000000 (Ival.Ball.expB' 80 28 (Ival.Ball.divNat 4096 (Ival.Ball.mulInt (-65025) (Ival.Ball.piB 80)))) = true := by decide +kernel
theorem c_sp_C_3_d0 : ballNear64 18333902816353844326 16 (Ival.Ball.expB' 80 28 (Ival.Ball.divNat 512 (Ival.Ball.mulInt (-1) (Ival.Ball.piB 80)))) = true := by decide +kernel
theorem c_sp_C_3_w : ballNear64 18221751824408159412 16 (Ival.Ball.expB' 80 28 (Ival.Ball.divNat 256 (Ival.Ball.mulInt (-1) (Ival.Ball.piB 80)))) = true := by decide +kernel
theorem c_sp_C_3_al : ballNear64 (-113187804032455044) 16 (some (Ival.Ball.divNat 512 (Ival.Ball.mulInt (-1) (Ival.Ball.piB 80)))) = true := by decide +kernel
theorem c_sp_C_3_tb : ballNear64 (-56593902016227522) 16 (some (Ival.Ball.divNat 1024 (Ival.Ball.mulInt (-1) (Ival.Ball.piB 80)))) = true := by decide +kernel
theorem c_sp_C_3_tail : ballLeRat 13537 12500000000000000 (Ival.Ball.expB' 80 28 (Ival.Ball.divNat 2048 (Ival.Ball.mulInt (-18225) (Ival.Ball.piB 80)))) = true := by decide +kernel
theorem c_sp_C_3_post : ballLeRat 1 100000000000000000000 (Ival.Ball.expB' 80 28 (Ival.Ball.divNat 2048 (Ival.Ball.mulInt (-65025) (Ival.Ball.piB 80)))) = true := by decide +kernel
theorem c_sp_C_4_d0 : ballNear64 18221751824408159412 16 (Ival.Ball.expB' 80 28 (Ival.Ball.divNat 256 (Ival.Ball.mulInt (-1) (Ival.Ball.piB 80)))) = true := by decide +kernel
theorem c_sp_C_4_w : ballNear64 17999503772784331673 16 (Ival.Ball.expB' 80 28 (Ival.Ball.divNat 128 (Ival.Ball.mulInt (-1) (Ival.Ball.piB 80)))) = true := by decide +kernel
theorem c_sp_C_4_al : ballNear64 (-226375608064910089) 16 (some (Ival.Ball.divNat 256 (Ival.Ball.mulInt (-1) (Ival.Ball.piB 80)))) = true := by decide +kernel
theorem c_sp_C_4_tb : ballNear64 (-113187804032455044) 16 (some (Ival.Ball.divNat 512 (Ival.Ball.mulInt (-1) (Ival.Ball.piB 80)))) = true := by decide +kernel
theorem c_sp_C_4_tail : ballLeRat 35411 25000000000000000 (Ival.Ball.expB' 80 28 (Ival.Ball.divNat 1024 (Ival.Ball.mulInt (-9025) (Ival.Ball.piB 80)))) = true := by decide +kernel
theorem c_sp_C_4_post : ballLeRat 1 100000000000000000000 (Ival.Ball.expB' 80 28 (Ival.Ball.divNat 1024 (Ival.Ball.mulInt (-65025) (Ival.Ball.piB 80)))) = true := by decide +kernel
theorem c_sp_C_5_d0 : ballNear64 17999503772784331673 16 (Ival.Ball.expB' 80 28 (Ival.Ball.divNat 128 (Ival.Ball.mulInt (-1) (Ival.Ball.piB 80)))) = true := by decide +kernel
theorem c_sp_C_5_w : ballNear64 17563106788488454300 16 (Ival.Ball.expB' 80 28 (Ival.Ball.divNat 64 (Ival.Ball.mulInt (-1) (Ival.Ball.piB 80)))) = true := by decide +kernel
theorem c_sp_C_5_al : ballNear64 (-452751216129820178) 16 (some (Ival.Ball.divNat 128 (Ival.Ball.mulInt (-1) (Ival.Ball.piB 80)))) = true := by decide +kernel
theorem c_sp_C_5_tb : ballNear64 (-226375608064910089) 16 (some (Ival.Ball.divNat 256 (Ival.Ball.mulInt (-1) (Ival.Ball.piB 80)))) = true := by decide +kernel
theorem c_sp_C_5_tail : ballLeRat 308313 1000000000000000000 (Ival.Ball.expB' 80 28 (Ival.Ball.divNat 512 (Ival.Ball.mulInt (-4761) (Ival.Ball.piB 80)))) = true := by decide +kernel
theorem c_sp_C_5_post : ballLeRat 1 100000000000000000000 (Ival.Ball.expB' 80 28 (Ival.Ball.divNat 512 (Ival.Ball.mulInt (-65025) (Ival.Ball.piB 80)))) = true := by decide +kernel
theorem c_sp_C_6_d0 : ballNear64 17563106788488454300 16 (Ival.Ball.expB' 80 28 (Ival.Ball.divNat 64 (Ival.Ball.mulInt (-1) (Ival.Ball.piB 80)))) = true := by decide +kernel
theorem c_sp_C_6_w : ballNear64 16721797561200666447 16 (Ival.Ball.expB' 80 28 (Ival.Ball.divNat 32 (Ival.Ball.mulInt (-1) (Ival.Ball.piB 80)))) = true := by decide +kernel
theorem c_sp_C_6_al : ballNear64 (-905502432259640355) 16 (some (Ival.Ball.divNat 64 (Ival.Ball.mulInt (-1) (Ival.Ball.piB 80)))) = true := by decide +kernel
theorem c_sp_C_6_tb : ballNear64 (-452751216129820178) 16 (some (Ival.Ball.divNat 128 (Ival.Ball.mulInt (-1) (Ival.Ball.piB 80)))) = true := by decide +kernel
theorem c_sp_C_6_tail : ballLeRat 119869 500000000000000000 (Ival.Ball.expB' 80 28 (Ival.Ball.divNat 256 (Ival.Ball.mulInt (-2401) (Ival.Ball.piB 80)))) = true := by decide +kernel
theorem c_sp_C_6_post : ballLeRat 1 100000000000000000000 (Ival.Ball.expB' 80 28 (Ival.Ball.divNat 256 (Ival.Ball.mulInt (-65025) (Ival.Ball.piB 80)))) = true := by decide +kernel
theorem c_tf_d0 : ballNear64 18446688806309906054 16 (Ival.Ball.expB' 80 28 (Ival.Ball.divNat 1048576 (Ival.Ball.mulInt (-1) (Ival.Ball.piB 80)))) = true := by decide +kernel
theorem c_tf_w : ballNear64 18446633539075844480 16 (Ival.Ball.expB' 80 28 (Ival.Ball.divNat 524288 (Ival.Ball.mulInt (-1) (Ival.Ball.piB 80)))) = true := by decide +kernel
theorem c_tf_cT : ballNear64 141917880451072 16 (some (Ival.Ball.ofRat 80 1082747501 140737488355328)) = true := by decide +kernel
theorem c_g0_tail_0 : ballLeRat 105111 100000000000000000 (Ival.Ball.expB' 80 28 (Ival.Ball.divNat 1 (Ival.Ball.mulInt (-9) (Ival.Ball.piB 80)))) = true := by decide +kernel
theorem c_g0_tail_1 : ballLeRat 243233 10000000000000000 (Ival.Ball.expB' 80 28 (Ival.Ball.divNat 1 (Ival.Ball.mulInt (-8) (Ival.Ball.piB 80)))) = true := by decide +kernel
theorem c_g0_tail_2 : ballLeRat 105111 100000000000000000 (Ival.Ball.expB' 80 28 (Ival.Ball.divNat 1 (Ival.Ball.mulInt (-9) (Ival.Ball.piB 80)))) = true := by decide +kernel
theorem c_g0_tail_3 : ballLeRat 61341 2000000000000000000 (Ival.Ball.expB' 80 28 (Ival.Ball.divNat 8 (Ival.Ball.mulInt (-81) (Ival.Ball.piB 80)))) = true := by decide +kernel
theorem c_g0_tail_4 : ballLeRat 105111 100000000000000000 (Ival.Ball.expB' 80 28 (Ival.Ball.divNat 1 (Ival.Ball.mulInt (-9) (Ival.Ball.piB 80)))) = true := by decide +kernel
theorem c_g0_tail_5 : ballLeRat 353 20000000000000000000 (Ival.Ball.expB' 80 28 (Ival.Ball.divNat 2 (Ival.Ball.mulInt (-25) (Ival.Ball.piB 80)))) = true := by decide +kernel
theorem c_g0_tail_6 : ballLeRat 105111 100000000000000000 (Ival.Ball.expB' 80 28 (Ival.Ball.divNat 1 (Ival.Ball.mulInt (-9) (Ival.Ball.piB 80)))) = true := by decide +kernel
theorem c_g0_tail_7 : ballLeRat 243233 10000000000000000 (Ival.Ball.expB' 80 28 (Ival.Ball.divNat 1 (Ival.Ball.mulInt (-8) (Ival.Ball.piB 80)))) = true := by decide +kernel
theorem c_g0_tail_8 : ballLeRat 105111 100000000000000000 (Ival.Ball.expB' 80 28 (Ival.Ball.divNat 1 (Ival.Ball.mulInt (-9) (Ival.Ball.piB 80)))) = true := by decide +kernel
theorem c_g0_tail_9 : ballLeRat 353 20000000000000000000 (Ival.Ball.expB' 80 28 (Ival.Ball.divNat 2 (Ival.Ball.mulInt (-25) (Ival.Ball.piB 80)))) = true := by decide +kernel
theorem c_g0_tail_10 : ballLeRat 105111 100000000000000000 (Ival.Ball.expB' 80 28 (Ival.Ball.divNat 1 (Ival.Ball.mulInt (-9) (Ival.Ball.piB 80)))) = true := by decide +kernel
theorem c_g0_tail_11 : ballLeRat 61341 2000000000000000000 (Ival.Ball.expB' 80 28 (Ival.Ball.divNat 8 (Ival.Ball.mulInt (-81) (Ival.Ball.piB 80)))) = true := by decide +kernel
theorem c_g0_cT_exp : ballLeRat 1 100000000000000000000 (Ival.Ball.expB' 80 28 (Ival.Ball.divNat 64 (Ival.Ball.mulInt (-3025) (Ival.Ball.piB 80)))) = true := by decide +kernel
theorem c_cT_ft_exp : ballLeRat 1 100000000000000000000 (Ival.Ball.expB' 80 28 (Ival.Ball.divNat 9765625 (Ival.Ball.mulInt (-3032264356) (Ival.Ball.piB 80)))) = true := by decide +kernel
theorem c_tail_RT : ballLeRat 1 100000000000000000000 (Ival.Ball.expB' 80 28 (Ival.Ball.divNat 64 (Ival.Ball.mulInt (-3288334335) (Ival.Ball.piB 80)))) = true := by decide +kernel
theorem c_tp_0_1 : ballLeRat 1 100000000000000000000 (Ival.Ball.expB' 80 28 (Ival.Ball.divNat 64 (Ival.Ball.mulInt (-495615) (Ival.Ball.piB 80)))) = true := by decide +kernel
theorem c_tp_0_2 : ballLeRat 1 100000000000000000000 (Ival.Ball.expB' 80 28 (Ival.Ball.divNat 64 (Ival.Ball.mulInt (-802815) (Ival.Ball.piB 80)))) = true := by decide +kernel
theorem c_tp_0_3 : ballLeRat 1 100000000000000000000 (Ival.Ball.expB' 80 28 (Ival.Ball.divNat 64 (Ival.Ball.mulInt (-12845055) (Ival.Ball.piB 80)))) = true := by decide +kernel
theorem c_tp_1_1 : ballLeRat 1 100000000000000000000 (Ival.Ball.expB' 80 28 (Ival.Ball.divNat 64 (Ival.Ball.mulInt (-663551) (Ival.Ball.piB 80)))) = true := by decide +kernel
theorem c_tp_1_2 : ballLeRat 1 100000000000000000000 (Ival.Ball.expB' 80 28 (Ival.Ball.divNat 64 (Ival.Ball.mulInt (-1605631) (Ival.Ball.piB 80)))) = true := by decide +kernel
theorem c_tp_1_3 : ballLeRat 1 100000000000000000000 (Ival.Ball.expB' 80 28 (Ival.Ball.divNat 64 (Ival.Ball.mulInt (-6422527) (Ival.Ball.piB 80)))) = true := by decide +kernel
theorem c_tp_2_1 : ballLeRat 1 100000000000000000000 (Ival.Ball.expB' 80 28 (Ival.Ball.divNat 64 (Ival.Ball.mulInt (-1023) (Ival.Ball.piB 80)))) = true := by decide +kernel
theorem c_tp_2_2 : ballLeRat 1 100000000000000000000 (Ival.Ball.expB' 80 28 (Ival.Ball.divNat 64 (Ival.Ball.mulInt (-3211263) (Ival.Ball.piB 80)))) = true := by decide +kernel
theorem c_tp_2_3 : ballLeRat 1 100000000000000000000 (Ival.Ball.expB' 80 28 (Ival.Ball.divNat 64 (Ival.Ball.mulInt (-3211263) (Ival.Ball.piB 80)))) = true := by decide +kernel
theorem c_tp_3_1 : ballLeRat 1 100000000000000000000 (Ival.Ball.expB' 80 28 (Ival.Ball.divNat 64 (Ival.Ball.mulInt (-2047) (Ival.Ball.piB 80)))) = true := by decide +kernel
theorem c_tp_3_2 : ballLeRat 1 100000000000000000000 (Ival.Ball.expB' 80 28 (Ival.Ball.divNat 64 (Ival.Ball.mulInt (-6422527) (Ival.Ball.piB 80)))) = true := by decide +kernel
theorem c_tp_3_3 : ballLeRat 1 100000000000000000000 (Ival.Ball.expB' 80 28 (Ival.Ball.divNat 64 (Ival.Ball.mulInt (-1605631) (Ival.Ball.piB 80)))) = true := by decide +kernel
theorem c_tp_4_1 : ballLeRat 1 100000000000000000000 (Ival.Ball.expB' 80 28 (Ival.Ball.divNat 64 (Ival.Ball.mulInt (-4095) (Ival.Ball.piB 80)))) = true := by decide +kernel
theorem c_tp_4_2 : ballLeRat 1 100000000000000000000 (Ival.Ball.expB' 80 28 (Ival.Ball.divNat 64 (Ival.Ball.mulInt (-12845055) (Ival.Ball.piB 80)))) = true := by decide +kernel
theorem c_tp_4_3 : ballLeRat 1 100000000000000000000 (Ival.Ball.expB' 80 28 (Ival.Ball.divNat 64 (Ival.Ball.mulInt (-802815) (Ival.Ball.piB 80)))) = true := by decide +kernel
theorem c_tp_5_1 : ballLeRat 1 100000000000000000000 (Ival.Ball.expB' 80 28 (Ival.Ball.divNat 64 (Ival.Ball.mulInt (-8191) (Ival.Ball.piB 80)))) = true := by decide +kernel
theorem c_tp_5_2 : ballLeRat 1 100000000000000000000 (Ival.Ball.expB' 80 28 (Ival.Ball.divNat 64 (Ival.Ball.mulInt (-25690111) (Ival.Ball.piB 80)))) = true := by decide +kernel
theorem c_tp_5_3 : ballLeRat 1 100000000000000000000 (Ival.Ball.expB' 80 28 (Ival.Ball.divNat 64 (Ival.Ball.mulInt (-401407) (Ival.Ball.piB 80)))) = true := by decide +kernel
theorem c_tp_6_1 : ballLeRat 1 100000000000000000000 (Ival.Ball.expB' 80 28 (Ival.Ball.divNat 64 (Ival.Ball.mulInt (-16383) (Ival.Ball.piB 80)))) = true := by decide +kernel
theorem c_tp_6_2 : ballLeRat 1 100000000000000000000 (Ival.Ball.expB' 80 28 (Ival.Ball.divNat 64 (Ival.Ball.mulInt (-51380223) (Ival.Ball.piB 80)))) = true := by decide +kernel
theorem c_tp_6_3 : ballLeRat 1 100000000000000000000 (Ival.Ball.expB' 80 28 (Ival.Ball.divNat 64 (Ival.Ball.mulInt (-200703) (Ival.Ball.piB 80)))) = true := by decide +kernel
theorem c_tp_7_1 : ballLeRat 1 100000000000000000000 (Ival.Ball.expB' 80 28 (Ival.Ball.divNat 64 (Ival.Ball.mulInt (-55083007) (Ival.Ball.piB 80)))) = true := by decide +kernel
theorem c_tp_7_2 : ballLeRat 1 100000000000000000000 (Ival.Ball.expB' 80 28 (Ival.Ball.divNat 64 (Ival.Ball.mulInt (-102760447) (Ival.Ball.piB 80)))) = true := by decide +kernel
theorem c_tp_7_3 : ballLeRat 1 100000000000000000000 (Ival.Ball.expB' 80 28 (Ival.Ball.divNat 64 (Ival.Ball.mulInt (-100351) (Ival.Ball.piB 80)))) = true := by decide +kernel
theorem c_tp_8_1 : ballLeRat 1 100000000000000000000 (Ival.Ball.expB' 80 28 (Ival.Ball.divNat 64 (Ival.Ball.mulInt (-163839999) (Ival.Ball.piB 80)))) = true := by decide +kernel
theorem c_tp_8_2 : ballLeRat 1 100000000000000000000 (Ival.Ball.expB' 80 28 (Ival.Ball.divNat 64 (Ival.Ball.mulInt (-205520895) (Ival.Ball.piB 80)))) = true := by decide +kernel
theorem c_tp_8_3 : ballLeRat 1 100000000000000000000 (Ival.Ball.expB' 80 28 (Ival.Ball.divNat 64 (Ival.Ball.mulInt (-50175) (Ival.Ball.piB 80)))) = true := by decide +kernel
theorem c_tp_9_1 : ballLeRat 1 100000000000000000000 (Ival.Ball.expB' 80 28 (Ival.Ball.divNat 64 (Ival.Ball.mulInt (-375160831) (Ival.Ball.piB 80)))) = true := by decide +kernel
theorem c_tp_9_2 : ballLeRat 1 100000000000000000000 (Ival.Ball.expB' 80 28 (Ival.Ball.divNat 64 (Ival.Ball.mulInt (-411041791) (Ival.Ball.piB 80)))) = true := by decide +kernel
theorem c_tp_9_3 : ballLeRat 1 100000000000000000000 (Ival.Ball.expB' 80 28 (Ival.Ball.divNat 64 (Ival.Ball.mulInt (-25087) (Ival.Ball.piB 80)))) = true := by decide +kernel
theorem c_tp_10_1 : ballLeRat 1 100000000000000000000 (Ival.Ball.expB' 80 28 (Ival.Ball.divNat 64 (Ival.Ball.mulInt (-800210943) (Ival.Ball.piB 80)))) = true := by decide +kernel
theorem c_tp_10_2 : ballLeRat 1 100000000000000000000 (Ival.Ball.expB' 80 28 (Ival.Ball.divNat 64 (Ival.Ball.mulInt (-822083583) (Ival.Ball.piB 80)))) = true := by decide +kernel
theorem c_tp_10_3 : ballLeRat 1 100000000000000000000 (Ival.Ball.expB' 80 28 (Ival.Ball.divNat 64 (Ival.Ball.mulInt (-12543) (Ival.Ball.piB 80)))) = true := by decide +kernel
theorem c_tp_11_1 : ballLeRat 1 100000000000000000000 (Ival.Ball.expB' 80 28 (Ival.Ball.divNat 64 (Ival.Ball.mulInt (-1622220799) (Ival.Ball.piB 80)))) = true := by decide +kernel
theorem c_tp_11_2 : ballLeRat 1 100000000000000000000 (Ival.Ball.expB' 80 28 (Ival.Ball.divNat 64 (Ival.Ball.mulInt (-1644167167) (Ival.Ball.piB 80)))) = true := by decide +kernel
theorem c_tp_11_3 : ballLeRat 1 100000000000000000000 (Ival.Ball.expB' 80 28 (Ival.Ball.divNat 64 (Ival.Ball.mulInt (-6271) (Ival.Ball.piB 80)))) = true := by decide +kernel
end SignUnc.Swar
