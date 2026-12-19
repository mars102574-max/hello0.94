import Direct300.Schedule

namespace Direct300.S0001

def slice : Slice := ⟨16384, 5766770, 17905, 11683488, 11665583⟩

theorem bounds : slice.Valid ∧ slice.pages = 359400 := by decide +kernel

def plan : Schedule 16384 5766770 17905 11683488 :=
  .leaf slice bounds.1

end Direct300.S0001

namespace Direct300.S0002

def slice : Slice := ⟨5766770, 10970484, 11683488, 23349073, 11665585⟩

theorem bounds : slice.Valid ∧ slice.pages = 325233 := by decide +kernel

def plan : Schedule 5766770 10970484 11683488 23349073 :=
  .leaf slice bounds.1

end Direct300.S0002

namespace Direct300.S0003

def slice : Slice := ⟨10970484, 16000000, 23349073, 35014654, 11665581⟩

theorem bounds : slice.Valid ∧ slice.pages = 314345 := by decide +kernel

def plan : Schedule 10970484 16000000 23349073 35014654 :=
  .leaf slice bounds.1

end Direct300.S0003

namespace Direct300.S0004

def slice : Slice := ⟨16000000, 21547278, 35014654, 48175189, 13160535⟩

theorem bounds : slice.Valid ∧ slice.pages = 346705 := by decide +kernel

def plan : Schedule 16000000 21547278 35014654 48175189 :=
  .leaf slice bounds.1

end Direct300.S0004

namespace Direct300.S0005

def slice : Slice := ⟨21547278, 27000000, 48175189, 61335722, 13160533⟩

theorem bounds : slice.Valid ∧ slice.pages = 340796 := by decide +kernel

def plan : Schedule 21547278 27000000 48175189 61335722 :=
  .leaf slice bounds.1

end Direct300.S0005

namespace Direct300.S0006

def slice : Slice := ⟨27000000, 31677148, 61335722, 72766203, 11430481⟩

theorem bounds : slice.Valid ∧ slice.pages = 292322 := by decide +kernel

def plan : Schedule 27000000 31677148 61335722 72766203 :=
  .leaf slice bounds.1

end Direct300.S0006

namespace Direct300.S0007

def slice : Slice := ⟨31677148, 36309781, 72766203, 84196684, 11430481⟩

theorem bounds : slice.Valid ∧ slice.pages = 289540 := by decide +kernel

def plan : Schedule 31677148 36309781 72766203 84196684 :=
  .leaf slice bounds.1

end Direct300.S0007

namespace Direct300.S0008

def slice : Slice := ⟨36309781, 40904637, 84196684, 95627163, 11430479⟩

theorem bounds : slice.Valid ∧ slice.pages = 287179 := by decide +kernel

def plan : Schedule 36309781 40904637 84196684 95627163 :=
  .leaf slice bounds.1

end Direct300.S0008

namespace Direct300.S0009

def slice : Slice := ⟨40904637, 45466747, 95627163, 107057643, 11430480⟩

theorem bounds : slice.Valid ∧ slice.pages = 285132 := by decide +kernel

def plan : Schedule 40904637 45466747 95627163 107057643 :=
  .leaf slice bounds.1

end Direct300.S0009

namespace Direct300.S0010

def slice : Slice := ⟨45466747, 50000000, 107057643, 118488123, 11430480⟩

theorem bounds : slice.Valid ∧ slice.pages = 283329 := by decide +kernel

def plan : Schedule 45466747 50000000 107057643 118488123 :=
  .leaf slice bounds.1

end Direct300.S0010

namespace Direct300.S0011

def slice : Slice := ⟨50000000, 54611690, 118488123, 130183559, 11695436⟩

theorem bounds : slice.Valid ∧ slice.pages = 288231 := by decide +kernel

def plan : Schedule 50000000 54611690 118488123 130183559 :=
  .leaf slice bounds.1

end Direct300.S0011

namespace Direct300.S0012

def slice : Slice := ⟨54611690, 59199100, 130183559, 141878994, 11695435⟩

theorem bounds : slice.Valid ∧ slice.pages = 286714 := by decide +kernel

def plan : Schedule 54611690 59199100 130183559 141878994 :=
  .leaf slice bounds.1

end Direct300.S0012

namespace Direct300.S0013

def slice : Slice := ⟨59199100, 63764453, 141878994, 153574428, 11695434⟩

theorem bounds : slice.Valid ∧ slice.pages = 285335 := by decide +kernel

def plan : Schedule 59199100 63764453 141878994 153574428 :=
  .leaf slice bounds.1

end Direct300.S0013

namespace Direct300.S0014

def slice : Slice := ⟨63764453, 68309614, 153574428, 165269862, 11695434⟩

theorem bounds : slice.Valid ∧ slice.pages = 284073 := by decide +kernel

def plan : Schedule 63764453 68309614 153574428 165269862 :=
  .leaf slice bounds.1

end Direct300.S0014

namespace Direct300.S0015

def slice : Slice := ⟨68309614, 72836169, 165269862, 176965298, 11695436⟩

theorem bounds : slice.Valid ∧ slice.pages = 282910 := by decide +kernel

def plan : Schedule 68309614 72836169 165269862 176965298 :=
  .leaf slice bounds.1

end Direct300.S0015

namespace Direct300.S0016

def slice : Slice := ⟨72836169, 77345482, 176965298, 188660732, 11695434⟩

theorem bounds : slice.Valid ∧ slice.pages = 281833 := by decide +kernel

def plan : Schedule 72836169 77345482 176965298 188660732 :=
  .leaf slice bounds.1

end Direct300.S0016

namespace Direct300.S0017

def slice : Slice := ⟨77345482, 81838738, 188660732, 200356166, 11695434⟩

theorem bounds : slice.Valid ∧ slice.pages = 280829 := by decide +kernel

def plan : Schedule 77345482 81838738 188660732 200356166 :=
  .leaf slice bounds.1

end Direct300.S0017

namespace Direct300.S0018

def slice : Slice := ⟨81838738, 86316977, 200356166, 212051600, 11695434⟩

theorem bounds : slice.Valid ∧ slice.pages = 279890 := by decide +kernel

def plan : Schedule 81838738 86316977 200356166 212051600 :=
  .leaf slice bounds.1

end Direct300.S0018

namespace Direct300.S0019

def slice : Slice := ⟨86316977, 90781117, 212051600, 223747035, 11695435⟩

theorem bounds : slice.Valid ∧ slice.pages = 279009 := by decide +kernel

def plan : Schedule 86316977 90781117 212051600 223747035 :=
  .leaf slice bounds.1

end Direct300.S0019

namespace Direct300.S0020

def slice : Slice := ⟨90781117, 95231974, 223747035, 235442468, 11695433⟩

theorem bounds : slice.Valid ∧ slice.pages = 278179 := by decide +kernel

def plan : Schedule 90781117 95231974 223747035 235442468 :=
  .leaf slice bounds.1

end Direct300.S0020

namespace Direct300.S0021

def slice : Slice := ⟨95231974, 99670281, 235442468, 247137905, 11695437⟩

theorem bounds : slice.Valid ∧ slice.pages = 277395 := by decide +kernel

def plan : Schedule 95231974 99670281 235442468 247137905 :=
  .leaf slice bounds.1

end Direct300.S0021

namespace Direct300.S0022

def slice : Slice := ⟨99670281, 104096693, 247137905, 258833337, 11695432⟩

theorem bounds : slice.Valid ∧ slice.pages = 276651 := by decide +kernel

def plan : Schedule 99670281 104096693 247137905 258833337 :=
  .leaf slice bounds.1

end Direct300.S0022

namespace Direct300.S0023

def slice : Slice := ⟨104096693, 108511808, 258833337, 270528772, 11695435⟩

theorem bounds : slice.Valid ∧ slice.pages = 275945 := by decide +kernel

def plan : Schedule 104096693 108511808 258833337 270528772 :=
  .leaf slice bounds.1

end Direct300.S0023

namespace Direct300.S0024

def slice : Slice := ⟨108511808, 112916166, 270528772, 282224208, 11695436⟩

theorem bounds : slice.Valid ∧ slice.pages = 275273 := by decide +kernel

def plan : Schedule 108511808 112916166 270528772 282224208 :=
  .leaf slice bounds.1

end Direct300.S0024

namespace Direct300.S0025

def slice : Slice := ⟨112916166, 117310260, 282224208, 293919642, 11695434⟩

theorem bounds : slice.Valid ∧ slice.pages = 274631 := by decide +kernel

def plan : Schedule 112916166 117310260 282224208 293919642 :=
  .leaf slice bounds.1

end Direct300.S0025

namespace Direct300.S0026

def slice : Slice := ⟨117310260, 121694542, 293919642, 305615075, 11695433⟩

theorem bounds : slice.Valid ∧ slice.pages = 274018 := by decide +kernel

def plan : Schedule 117310260 121694542 293919642 305615075 :=
  .leaf slice bounds.1

end Direct300.S0026

namespace Direct300.S0027

def slice : Slice := ⟨121694542, 126069429, 305615075, 317310510, 11695435⟩

theorem bounds : slice.Valid ∧ slice.pages = 273431 := by decide +kernel

def plan : Schedule 121694542 126069429 305615075 317310510 :=
  .leaf slice bounds.1

end Direct300.S0027

namespace Direct300.S0028

def slice : Slice := ⟨126069429, 130435303, 317310510, 329005945, 11695435⟩

theorem bounds : slice.Valid ∧ slice.pages = 272868 := by decide +kernel

def plan : Schedule 126069429 130435303 317310510 329005945 :=
  .leaf slice bounds.1

end Direct300.S0028

namespace Direct300.S0029

def slice : Slice := ⟨130435303, 134792519, 329005945, 340701378, 11695433⟩

theorem bounds : slice.Valid ∧ slice.pages = 272326 := by decide +kernel

def plan : Schedule 130435303 134792519 329005945 340701378 :=
  .leaf slice bounds.1

end Direct300.S0029

namespace Direct300.S0030

def slice : Slice := ⟨134792519, 139141406, 340701378, 352396814, 11695436⟩

theorem bounds : slice.Valid ∧ slice.pages = 271806 := by decide +kernel

def plan : Schedule 134792519 139141406 340701378 352396814 :=
  .leaf slice bounds.1

end Direct300.S0030

namespace Direct300.S0031

def slice : Slice := ⟨139141406, 143482270, 352396814, 364092250, 11695436⟩

theorem bounds : slice.Valid ∧ slice.pages = 271304 := by decide +kernel

def plan : Schedule 139141406 143482270 352396814 364092250 :=
  .leaf slice bounds.1

end Direct300.S0031

namespace Direct300.S0032

def slice : Slice := ⟨143482270, 147815395, 364092250, 375787683, 11695433⟩

theorem bounds : slice.Valid ∧ slice.pages = 270821 := by decide +kernel

def plan : Schedule 143482270 147815395 364092250 375787683 :=
  .leaf slice bounds.1

end Direct300.S0032

namespace Direct300.S0033

def slice : Slice := ⟨147815395, 152141048, 375787683, 387483118, 11695435⟩

theorem bounds : slice.Valid ∧ slice.pages = 270354 := by decide +kernel

def plan : Schedule 147815395 152141048 375787683 387483118 :=
  .leaf slice bounds.1

end Direct300.S0033

namespace Direct300.S0034

def slice : Slice := ⟨152141048, 156459479, 387483118, 399178552, 11695434⟩

theorem bounds : slice.Valid ∧ slice.pages = 269902 := by decide +kernel

def plan : Schedule 152141048 156459479 387483118 399178552 :=
  .leaf slice bounds.1

end Direct300.S0034

namespace Direct300.S0035

def slice : Slice := ⟨156459479, 160770921, 399178552, 410873986, 11695434⟩

theorem bounds : slice.Valid ∧ slice.pages = 269466 := by decide +kernel

def plan : Schedule 156459479 160770921 399178552 410873986 :=
  .leaf slice bounds.1

end Direct300.S0035

namespace Direct300.S0036

def slice : Slice := ⟨160770921, 165075594, 410873986, 422569419, 11695433⟩

theorem bounds : slice.Valid ∧ slice.pages = 269043 := by decide +kernel

def plan : Schedule 160770921 165075594 410873986 422569419 :=
  .leaf slice bounds.1

end Direct300.S0036

namespace Direct300.S0037

def slice : Slice := ⟨165075594, 169373707, 422569419, 434264857, 11695438⟩

theorem bounds : slice.Valid ∧ slice.pages = 268633 := by decide +kernel

def plan : Schedule 165075594 169373707 422569419 434264857 :=
  .leaf slice bounds.1

end Direct300.S0037

namespace Direct300.S0038

def slice : Slice := ⟨169373707, 173665452, 434264857, 445960288, 11695431⟩

theorem bounds : slice.Valid ∧ slice.pages = 268235 := by decide +kernel

def plan : Schedule 169373707 173665452 434264857 445960288 :=
  .leaf slice bounds.1

end Direct300.S0038

namespace Direct300.S0039

def slice : Slice := ⟨173665452, 177951017, 445960288, 457655726, 11695438⟩

theorem bounds : slice.Valid ∧ slice.pages = 267848 := by decide +kernel

def plan : Schedule 173665452 177951017 445960288 457655726 :=
  .leaf slice bounds.1

end Direct300.S0039

namespace Direct300.S0040

def slice : Slice := ⟨177951017, 182230574, 457655726, 469351159, 11695433⟩

theorem bounds : slice.Valid ∧ slice.pages = 267473 := by decide +kernel

def plan : Schedule 177951017 182230574 457655726 469351159 :=
  .leaf slice bounds.1

end Direct300.S0040

namespace Direct300.S0041

def slice : Slice := ⟨182230574, 186504290, 469351159, 481046594, 11695435⟩

theorem bounds : slice.Valid ∧ slice.pages = 267108 := by decide +kernel

def plan : Schedule 182230574 186504290 469351159 481046594 :=
  .leaf slice bounds.1

end Direct300.S0041

namespace Direct300.S0042

def slice : Slice := ⟨186504290, 190772321, 481046594, 492742029, 11695435⟩

theorem bounds : slice.Valid ∧ slice.pages = 266752 := by decide +kernel

def plan : Schedule 186504290 190772321 481046594 492742029 :=
  .leaf slice bounds.1

end Direct300.S0042

namespace Direct300.S0043

def slice : Slice := ⟨190772321, 195034816, 492742029, 504437463, 11695434⟩

theorem bounds : slice.Valid ∧ slice.pages = 266406 := by decide +kernel

def plan : Schedule 190772321 195034816 492742029 504437463 :=
  .leaf slice bounds.1

end Direct300.S0043

namespace Direct300.S0044

def slice : Slice := ⟨195034816, 199291917, 504437463, 516132895, 11695432⟩

theorem bounds : slice.Valid ∧ slice.pages = 266069 := by decide +kernel

def plan : Schedule 195034816 199291917 504437463 516132895 :=
  .leaf slice bounds.1

end Direct300.S0044

namespace Direct300.S0045

def slice : Slice := ⟨199291917, 203543760, 516132895, 527828331, 11695436⟩

theorem bounds : slice.Valid ∧ slice.pages = 265741 := by decide +kernel

def plan : Schedule 199291917 203543760 516132895 527828331 :=
  .leaf slice bounds.1

end Direct300.S0045

namespace Direct300.S0046

def slice : Slice := ⟨203543760, 207790473, 527828331, 539523767, 11695436⟩

theorem bounds : slice.Valid ∧ slice.pages = 265420 := by decide +kernel

def plan : Schedule 203543760 207790473 527828331 539523767 :=
  .leaf slice bounds.1

end Direct300.S0046

namespace Direct300.S0047

def slice : Slice := ⟨207790473, 212032178, 539523767, 551219200, 11695433⟩

theorem bounds : slice.Valid ∧ slice.pages = 265107 := by decide +kernel

def plan : Schedule 207790473 212032178 539523767 551219200 :=
  .leaf slice bounds.1

end Direct300.S0047

namespace Direct300.S0048

def slice : Slice := ⟨212032178, 216268993, 551219200, 562914634, 11695434⟩

theorem bounds : slice.Valid ∧ slice.pages = 264801 := by decide +kernel

def plan : Schedule 212032178 216268993 551219200 562914634 :=
  .leaf slice bounds.1

end Direct300.S0048

namespace Direct300.S0049

def slice : Slice := ⟨216268993, 220501031, 562914634, 574610070, 11695436⟩

theorem bounds : slice.Valid ∧ slice.pages = 264503 := by decide +kernel

def plan : Schedule 216268993 220501031 562914634 574610070 :=
  .leaf slice bounds.1

end Direct300.S0049

namespace Direct300.S0050

def slice : Slice := ⟨220501031, 224728398, 574610070, 586305503, 11695433⟩

theorem bounds : slice.Valid ∧ slice.pages = 264211 := by decide +kernel

def plan : Schedule 220501031 224728398 574610070 586305503 :=
  .leaf slice bounds.1

end Direct300.S0050

namespace Direct300.S0051

def slice : Slice := ⟨224728398, 228951198, 586305503, 598000938, 11695435⟩

theorem bounds : slice.Valid ∧ slice.pages = 263925 := by decide +kernel

def plan : Schedule 224728398 228951198 586305503 598000938 :=
  .leaf slice bounds.1

end Direct300.S0051

namespace Direct300.S0052

def slice : Slice := ⟨228951198, 233169529, 598000938, 609696374, 11695436⟩

theorem bounds : slice.Valid ∧ slice.pages = 263646 := by decide +kernel

def plan : Schedule 228951198 233169529 598000938 609696374 :=
  .leaf slice bounds.1

end Direct300.S0052

namespace Direct300.S0053

def slice : Slice := ⟨233169529, 237383485, 609696374, 621391807, 11695433⟩

theorem bounds : slice.Valid ∧ slice.pages = 263373 := by decide +kernel

def plan : Schedule 233169529 237383485 609696374 621391807 :=
  .leaf slice bounds.1

end Direct300.S0053

namespace Direct300.S0054

def slice : Slice := ⟨237383485, 241593158, 621391807, 633087241, 11695434⟩

theorem bounds : slice.Valid ∧ slice.pages = 263105 := by decide +kernel

def plan : Schedule 237383485 241593158 621391807 633087241 :=
  .leaf slice bounds.1

end Direct300.S0054

namespace Direct300.S0055

def slice : Slice := ⟨241593158, 245798635, 633087241, 644782674, 11695433⟩

theorem bounds : slice.Valid ∧ slice.pages = 262843 := by decide +kernel

def plan : Schedule 241593158 245798635 633087241 644782674 :=
  .leaf slice bounds.1

end Direct300.S0055

namespace Direct300.S0056

def slice : Slice := ⟨245798635, 250000000, 644782674, 656478109, 11695435⟩

theorem bounds : slice.Valid ∧ slice.pages = 262586 := by decide +kernel

def plan : Schedule 245798635 250000000 644782674 656478109 :=
  .leaf slice bounds.1

end Direct300.S0056

namespace Direct300.S0057

def slice : Slice := ⟨250000000, 254110826, 656478109, 667932386, 11454277⟩

theorem bounds : slice.Valid ∧ slice.pages = 256927 := by decide +kernel

def plan : Schedule 250000000 254110826 656478109 667932386 :=
  .leaf slice bounds.1

end Direct300.S0057

namespace Direct300.S0058

def slice : Slice := ⟨254110826, 258217858, 667932386, 679386661, 11454275⟩

theorem bounds : slice.Valid ∧ slice.pages = 256690 := by decide +kernel

def plan : Schedule 254110826 258217858 667932386 679386661 :=
  .leaf slice bounds.1

end Direct300.S0058

namespace Direct300.S0059

def slice : Slice := ⟨258217858, 262321168, 679386661, 690840939, 11454278⟩

theorem bounds : slice.Valid ∧ slice.pages = 256457 := by decide +kernel

def plan : Schedule 258217858 262321168 679386661 690840939 :=
  .leaf slice bounds.1

end Direct300.S0059

namespace Direct300.S0060

def slice : Slice := ⟨262321168, 266420822, 690840939, 702295215, 11454276⟩

theorem bounds : slice.Valid ∧ slice.pages = 256229 := by decide +kernel

def plan : Schedule 262321168 266420822 690840939 702295215 :=
  .leaf slice bounds.1

end Direct300.S0060

namespace Direct300.S0061

def slice : Slice := ⟨266420822, 270516888, 702295215, 713749493, 11454278⟩

theorem bounds : slice.Valid ∧ slice.pages = 256005 := by decide +kernel

def plan : Schedule 266420822 270516888 702295215 713749493 :=
  .leaf slice bounds.1

end Direct300.S0061

namespace Direct300.S0062

def slice : Slice := ⟨270516888, 274609428, 713749493, 725203768, 11454275⟩

theorem bounds : slice.Valid ∧ slice.pages = 255784 := by decide +kernel

def plan : Schedule 270516888 274609428 713749493 725203768 :=
  .leaf slice bounds.1

end Direct300.S0062

namespace Direct300.S0063

def slice : Slice := ⟨274609428, 278698504, 725203768, 736658045, 11454277⟩

theorem bounds : slice.Valid ∧ slice.pages = 255568 := by decide +kernel

def plan : Schedule 274609428 278698504 725203768 736658045 :=
  .leaf slice bounds.1

end Direct300.S0063

namespace Direct300.S0064

def slice : Slice := ⟨278698504, 282784175, 736658045, 748112319, 11454274⟩

theorem bounds : slice.Valid ∧ slice.pages = 255355 := by decide +kernel

def plan : Schedule 278698504 282784175 736658045 748112319 :=
  .leaf slice bounds.1

end Direct300.S0064

namespace Direct300.S0065

def slice : Slice := ⟨282784175, 286866500, 748112319, 759566599, 11454280⟩

theorem bounds : slice.Valid ∧ slice.pages = 255146 := by decide +kernel

def plan : Schedule 282784175 286866500 748112319 759566599 :=
  .leaf slice bounds.1

end Direct300.S0065

namespace Direct300.S0066

def slice : Slice := ⟨286866500, 290945533, 759566599, 771020874, 11454275⟩

theorem bounds : slice.Valid ∧ slice.pages = 254940 := by decide +kernel

def plan : Schedule 286866500 290945533 759566599 771020874 :=
  .leaf slice bounds.1

end Direct300.S0066

namespace Direct300.S0067

def slice : Slice := ⟨290945533, 295021328, 771020874, 782475150, 11454276⟩

theorem bounds : slice.Valid ∧ slice.pages = 254738 := by decide +kernel

def plan : Schedule 290945533 295021328 771020874 782475150 :=
  .leaf slice bounds.1

end Direct300.S0067

namespace Direct300.S0068

def slice : Slice := ⟨295021328, 299093938, 782475150, 793929425, 11454275⟩

theorem bounds : slice.Valid ∧ slice.pages = 254539 := by decide +kernel

def plan : Schedule 295021328 299093938 782475150 793929425 :=
  .leaf slice bounds.1

end Direct300.S0068

namespace Direct300.S0069

def slice : Slice := ⟨299093938, 303163414, 793929425, 805383704, 11454279⟩

theorem bounds : slice.Valid ∧ slice.pages = 254343 := by decide +kernel

def plan : Schedule 299093938 303163414 793929425 805383704 :=
  .leaf slice bounds.1

end Direct300.S0069

namespace Direct300.S0070

def slice : Slice := ⟨303163414, 307229804, 805383704, 816837979, 11454275⟩

theorem bounds : slice.Valid ∧ slice.pages = 254150 := by decide +kernel

def plan : Schedule 303163414 307229804 805383704 816837979 :=
  .leaf slice bounds.1

end Direct300.S0070

namespace Direct300.S0071

def slice : Slice := ⟨307229804, 311293156, 816837979, 828292254, 11454275⟩

theorem bounds : slice.Valid ∧ slice.pages = 253960 := by decide +kernel

def plan : Schedule 307229804 311293156 816837979 828292254 :=
  .leaf slice bounds.1

end Direct300.S0071

namespace Direct300.S0072

def slice : Slice := ⟨311293156, 315353517, 828292254, 839746530, 11454276⟩

theorem bounds : slice.Valid ∧ slice.pages = 253773 := by decide +kernel

def plan : Schedule 311293156 315353517 828292254 839746530 :=
  .leaf slice bounds.1

end Direct300.S0072

namespace Direct300.S0073

def slice : Slice := ⟨315353517, 319410932, 839746530, 851200807, 11454277⟩

theorem bounds : slice.Valid ∧ slice.pages = 253589 := by decide +kernel

def plan : Schedule 315353517 319410932 839746530 851200807 :=
  .leaf slice bounds.1

end Direct300.S0073

namespace Direct300.S0074

def slice : Slice := ⟨319410932, 323465444, 851200807, 862655084, 11454277⟩

theorem bounds : slice.Valid ∧ slice.pages = 253407 := by decide +kernel

def plan : Schedule 319410932 323465444 851200807 862655084 :=
  .leaf slice bounds.1

end Direct300.S0074

namespace Direct300.S0075

def slice : Slice := ⟨323465444, 327517096, 862655084, 874109361, 11454277⟩

theorem bounds : slice.Valid ∧ slice.pages = 253229 := by decide +kernel

def plan : Schedule 323465444 327517096 862655084 874109361 :=
  .leaf slice bounds.1

end Direct300.S0075

namespace Direct300.S0076

def slice : Slice := ⟨327517096, 331565929, 874109361, 885563637, 11454276⟩

theorem bounds : slice.Valid ∧ slice.pages = 253053 := by decide +kernel

def plan : Schedule 327517096 331565929 874109361 885563637 :=
  .leaf slice bounds.1

end Direct300.S0076

namespace Direct300.S0077

def slice : Slice := ⟨331565929, 335611983, 885563637, 897017913, 11454276⟩

theorem bounds : slice.Valid ∧ slice.pages = 252879 := by decide +kernel

def plan : Schedule 331565929 335611983 885563637 897017913 :=
  .leaf slice bounds.1

end Direct300.S0077

namespace Direct300.S0078

def slice : Slice := ⟨335611983, 339655298, 897017913, 908472190, 11454277⟩

theorem bounds : slice.Valid ∧ slice.pages = 252708 := by decide +kernel

def plan : Schedule 335611983 339655298 897017913 908472190 :=
  .leaf slice bounds.1

end Direct300.S0078

namespace Direct300.S0079

def slice : Slice := ⟨339655298, 343695911, 908472190, 919926465, 11454275⟩

theorem bounds : slice.Valid ∧ slice.pages = 252539 := by decide +kernel

def plan : Schedule 339655298 343695911 908472190 919926465 :=
  .leaf slice bounds.1

end Direct300.S0079

namespace Direct300.S0080

def slice : Slice := ⟨343695911, 347733860, 919926465, 931380741, 11454276⟩

theorem bounds : slice.Valid ∧ slice.pages = 252372 := by decide +kernel

def plan : Schedule 343695911 347733860 919926465 931380741 :=
  .leaf slice bounds.1

end Direct300.S0080

namespace Direct300.S0081

def slice : Slice := ⟨347733860, 351769181, 931380741, 942835019, 11454278⟩

theorem bounds : slice.Valid ∧ slice.pages = 252208 := by decide +kernel

def plan : Schedule 347733860 351769181 931380741 942835019 :=
  .leaf slice bounds.1

end Direct300.S0081

namespace Direct300.S0082

def slice : Slice := ⟨351769181, 355801908, 942835019, 954289295, 11454276⟩

theorem bounds : slice.Valid ∧ slice.pages = 252046 := by decide +kernel

def plan : Schedule 351769181 355801908 942835019 954289295 :=
  .leaf slice bounds.1

end Direct300.S0082

namespace Direct300.S0083

def slice : Slice := ⟨355801908, 359832077, 954289295, 965743571, 11454276⟩

theorem bounds : slice.Valid ∧ slice.pages = 251886 := by decide +kernel

def plan : Schedule 355801908 359832077 954289295 965743571 :=
  .leaf slice bounds.1

end Direct300.S0083

namespace Direct300.S0084

def slice : Slice := ⟨359832077, 363859720, 965743571, 977197848, 11454277⟩

theorem bounds : slice.Valid ∧ slice.pages = 251728 := by decide +kernel

def plan : Schedule 359832077 363859720 965743571 977197848 :=
  .leaf slice bounds.1

end Direct300.S0084

namespace Direct300.S0085

def slice : Slice := ⟨363859720, 367884871, 977197848, 988652125, 11454277⟩

theorem bounds : slice.Valid ∧ slice.pages = 251572 := by decide +kernel

def plan : Schedule 363859720 367884871 977197848 988652125 :=
  .leaf slice bounds.1

end Direct300.S0085

namespace Direct300.S0086

def slice : Slice := ⟨367884871, 371907561, 988652125, 1000106403, 11454278⟩

theorem bounds : slice.Valid ∧ slice.pages = 251419 := by decide +kernel

def plan : Schedule 367884871 371907561 988652125 1000106403 :=
  .leaf slice bounds.1

end Direct300.S0086

namespace Direct300.S0087

def slice : Slice := ⟨371907561, 375927820, 1000106403, 1011560676, 11454273⟩

theorem bounds : slice.Valid ∧ slice.pages = 251267 := by decide +kernel

def plan : Schedule 371907561 375927820 1000106403 1011560676 :=
  .leaf slice bounds.1

end Direct300.S0087

namespace Direct300.S0088

def slice : Slice := ⟨375927820, 379945680, 1011560676, 1023014952, 11454276⟩

theorem bounds : slice.Valid ∧ slice.pages = 251117 := by decide +kernel

def plan : Schedule 375927820 379945680 1011560676 1023014952 :=
  .leaf slice bounds.1

end Direct300.S0088

namespace Direct300.S0089

def slice : Slice := ⟨379945680, 383961171, 1023014952, 1034469231, 11454279⟩

theorem bounds : slice.Valid ∧ slice.pages = 250969 := by decide +kernel

def plan : Schedule 379945680 383961171 1023014952 1034469231 :=
  .leaf slice bounds.1

end Direct300.S0089

namespace Direct300.S0090

def slice : Slice := ⟨383961171, 387974320, 1034469231, 1045923507, 11454276⟩

theorem bounds : slice.Valid ∧ slice.pages = 250822 := by decide +kernel

def plan : Schedule 383961171 387974320 1034469231 1045923507 :=
  .leaf slice bounds.1

end Direct300.S0090

namespace Direct300.S0091

def slice : Slice := ⟨387974320, 391985156, 1045923507, 1057377781, 11454274⟩

theorem bounds : slice.Valid ∧ slice.pages = 250678 := by decide +kernel

def plan : Schedule 387974320 391985156 1045923507 1057377781 :=
  .leaf slice bounds.1

end Direct300.S0091

namespace Direct300.S0092

def slice : Slice := ⟨391985156, 395993708, 1057377781, 1068832060, 11454279⟩

theorem bounds : slice.Valid ∧ slice.pages = 250535 := by decide +kernel

def plan : Schedule 391985156 395993708 1057377781 1068832060 :=
  .leaf slice bounds.1

end Direct300.S0092

namespace Direct300.S0093

def slice : Slice := ⟨395993708, 400000000, 1068832060, 1080286334, 11454274⟩

theorem bounds : slice.Valid ∧ slice.pages = 250394 := by decide +kernel

def plan : Schedule 395993708 400000000 1068832060 1080286334 :=
  .leaf slice bounds.1

end Direct300.S0093

namespace Direct300.S0094

def slice : Slice := ⟨400000000, 404179380, 1080286334, 1092242284, 11955950⟩

theorem bounds : slice.Valid ∧ slice.pages = 261212 := by decide +kernel

def plan : Schedule 400000000 404179380 1080286334 1092242284 :=
  .leaf slice bounds.1

end Direct300.S0094

namespace Direct300.S0095

def slice : Slice := ⟨404179380, 408356357, 1092242284, 1104198231, 11955947⟩

theorem bounds : slice.Valid ∧ slice.pages = 261062 := by decide +kernel

def plan : Schedule 404179380 408356357 1092242284 1104198231 :=
  .leaf slice bounds.1

end Direct300.S0095

namespace Direct300.S0096

def slice : Slice := ⟨408356357, 412530961, 1104198231, 1116154180, 11955949⟩

theorem bounds : slice.Valid ∧ slice.pages = 260913 := by decide +kernel

def plan : Schedule 408356357 412530961 1104198231 1116154180 :=
  .leaf slice bounds.1

end Direct300.S0096

namespace Direct300.S0097

def slice : Slice := ⟨412530961, 416703219, 1116154180, 1128110130, 11955950⟩

theorem bounds : slice.Valid ∧ slice.pages = 260767 := by decide +kernel

def plan : Schedule 412530961 416703219 1116154180 1128110130 :=
  .leaf slice bounds.1

end Direct300.S0097

namespace Direct300.S0098

def slice : Slice := ⟨416703219, 420873158, 1128110130, 1140066076, 11955946⟩

theorem bounds : slice.Valid ∧ slice.pages = 260622 := by decide +kernel

def plan : Schedule 416703219 420873158 1128110130 1140066076 :=
  .leaf slice bounds.1

end Direct300.S0098

namespace Direct300.S0099

def slice : Slice := ⟨420873158, 425040806, 1140066076, 1152022025, 11955949⟩

theorem bounds : slice.Valid ∧ slice.pages = 260478 := by decide +kernel

def plan : Schedule 420873158 425040806 1140066076 1152022025 :=
  .leaf slice bounds.1

end Direct300.S0099

namespace Direct300.S0100

def slice : Slice := ⟨425040806, 429206189, 1152022025, 1163977974, 11955949⟩

theorem bounds : slice.Valid ∧ slice.pages = 260337 := by decide +kernel

def plan : Schedule 425040806 429206189 1152022025 1163977974 :=
  .leaf slice bounds.1

end Direct300.S0100

namespace Direct300.G01

def b11 : Schedule 16384 5766770 17905 11683488 :=
  S0001.plan

def b12 : Schedule 5766770 16000000 11683488 35014654 :=
  (.join S0002.plan S0003.plan)

def b13 : Schedule 16000000 27000000 35014654 61335722 :=
  (.join S0004.plan S0005.plan)

def b15 : Schedule 27000000 250000000 61335722 656478109 :=
  (.join
    (.join
      (.join
        (.join
          (.join
            S0006.plan
            (.join S0007.plan S0008.plan))
          (.join
            S0009.plan
            (.join S0010.plan S0011.plan)))
        (.join
          (.join
            S0012.plan
            (.join S0013.plan S0014.plan))
          (.join
            S0015.plan
            (.join S0016.plan S0017.plan))))
      (.join
        (.join
          (.join
            S0018.plan
            (.join S0019.plan S0020.plan))
          (.join
            S0021.plan
            (.join S0022.plan S0023.plan)))
        (.join
          (.join
            S0024.plan
            (.join S0025.plan S0026.plan))
          (.join
            (.join S0027.plan S0028.plan)
            (.join S0029.plan S0030.plan)))))
    (.join
      (.join
        (.join
          (.join
            S0031.plan
            (.join S0032.plan S0033.plan))
          (.join
            S0034.plan
            (.join S0035.plan S0036.plan)))
        (.join
          (.join
            S0037.plan
            (.join S0038.plan S0039.plan))
          (.join
            (.join S0040.plan S0041.plan)
            (.join S0042.plan S0043.plan))))
      (.join
        (.join
          (.join
            S0044.plan
            (.join S0045.plan S0046.plan))
          (.join
            S0047.plan
            (.join S0048.plan S0049.plan)))
        (.join
          (.join
            S0050.plan
            (.join S0051.plan S0052.plan))
          (.join
            (.join S0053.plan S0054.plan)
            (.join S0055.plan S0056.plan))))))

def b16 : Schedule 250000000 429206189 656478109 1163977974 :=
  (.join
    (.join
      (.join
        (.join
          (.join S0057.plan S0058.plan)
          (.join
            S0059.plan
            (.join S0060.plan S0061.plan)))
        (.join
          (.join
            S0062.plan
            (.join S0063.plan S0064.plan))
          (.join
            S0065.plan
            (.join S0066.plan S0067.plan))))
      (.join
        (.join
          (.join S0068.plan S0069.plan)
          (.join
            S0070.plan
            (.join S0071.plan S0072.plan)))
        (.join
          (.join
            S0073.plan
            (.join S0074.plan S0075.plan))
          (.join
            S0076.plan
            (.join S0077.plan S0078.plan)))))
    (.join
      (.join
        (.join
          (.join S0079.plan S0080.plan)
          (.join
            S0081.plan
            (.join S0082.plan S0083.plan)))
        (.join
          (.join
            S0084.plan
            (.join S0085.plan S0086.plan))
          (.join
            S0087.plan
            (.join S0088.plan S0089.plan))))
      (.join
        (.join
          (.join S0090.plan S0091.plan)
          (.join
            S0092.plan
            (.join S0093.plan S0094.plan)))
        (.join
          (.join
            S0095.plan
            (.join S0096.plan S0097.plan))
          (.join
            S0098.plan
            (.join S0099.plan S0100.plan))))))

end Direct300.G01
