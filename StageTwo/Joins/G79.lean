import Direct300.Schedule

namespace Direct300.S7801

def slice : Slice := ⟨26943913866, 26947212500, 90821623650, 90833267599, 11643949⟩

theorem bounds : slice.Valid ∧ slice.pages = 206165 := by decide +kernel

def plan : Schedule 26943913866 26947212500 90821623650 90833267599 :=
  .leaf slice bounds.1

end Direct300.S7801

namespace Direct300.S7802

def slice : Slice := ⟨26947212500, 26950511116, 90833267599, 90844911548, 11643949⟩

theorem bounds : slice.Valid ∧ slice.pages = 206164 := by decide +kernel

def plan : Schedule 26947212500 26950511116 90833267599 90844911548 :=
  .leaf slice bounds.1

end Direct300.S7802

namespace Direct300.S7803

def slice : Slice := ⟨26950511116, 26953809714, 90844911548, 90856555498, 11643950⟩

theorem bounds : slice.Valid ∧ slice.pages = 206163 := by decide +kernel

def plan : Schedule 26950511116 26953809714 90844911548 90856555498 :=
  .leaf slice bounds.1

end Direct300.S7803

namespace Direct300.S7804

def slice : Slice := ⟨26953809714, 26957108293, 90856555498, 90868199445, 11643947⟩

theorem bounds : slice.Valid ∧ slice.pages = 206162 := by decide +kernel

def plan : Schedule 26953809714 26957108293 90856555498 90868199445 :=
  .leaf slice bounds.1

end Direct300.S7804

namespace Direct300.S7805

def slice : Slice := ⟨26957108293, 26960406854, 90868199445, 90879843394, 11643949⟩

theorem bounds : slice.Valid ∧ slice.pages = 206161 := by decide +kernel

def plan : Schedule 26957108293 26960406854 90868199445 90879843394 :=
  .leaf slice bounds.1

end Direct300.S7805

namespace Direct300.S7806

def slice : Slice := ⟨26960406854, 26963705398, 90879843394, 90891487346, 11643952⟩

theorem bounds : slice.Valid ∧ slice.pages = 206159 := by decide +kernel

def plan : Schedule 26960406854 26963705398 90879843394 90891487346 :=
  .leaf slice bounds.1

end Direct300.S7806

namespace Direct300.S7807

def slice : Slice := ⟨26963705398, 26967003923, 90891487346, 90903131296, 11643950⟩

theorem bounds : slice.Valid ∧ slice.pages = 206158 := by decide +kernel

def plan : Schedule 26963705398 26967003923 90891487346 90903131296 :=
  .leaf slice bounds.1

end Direct300.S7807

namespace Direct300.S7808

def slice : Slice := ⟨26967003923, 26970302429, 90903131296, 90914775242, 11643946⟩

theorem bounds : slice.Valid ∧ slice.pages = 206157 := by decide +kernel

def plan : Schedule 26967003923 26970302429 90903131296 90914775242 :=
  .leaf slice bounds.1

end Direct300.S7808

namespace Direct300.S7809

def slice : Slice := ⟨26970302429, 26973600918, 90914775242, 90926419193, 11643951⟩

theorem bounds : slice.Valid ∧ slice.pages = 206156 := by decide +kernel

def plan : Schedule 26970302429 26973600918 90914775242 90926419193 :=
  .leaf slice bounds.1

end Direct300.S7809

namespace Direct300.S7810

def slice : Slice := ⟨26973600918, 26976899388, 90926419193, 90938063141, 11643948⟩

theorem bounds : slice.Valid ∧ slice.pages = 206155 := by decide +kernel

def plan : Schedule 26973600918 26976899388 90926419193 90938063141 :=
  .leaf slice bounds.1

end Direct300.S7810

namespace Direct300.S7811

def slice : Slice := ⟨26976899388, 26980197841, 90938063141, 90949707093, 11643952⟩

theorem bounds : slice.Valid ∧ slice.pages = 206154 := by decide +kernel

def plan : Schedule 26976899388 26980197841 90938063141 90949707093 :=
  .leaf slice bounds.1

end Direct300.S7811

namespace Direct300.S7812

def slice : Slice := ⟨26980197841, 26983496275, 90949707093, 90961351041, 11643948⟩

theorem bounds : slice.Valid ∧ slice.pages = 206153 := by decide +kernel

def plan : Schedule 26980197841 26983496275 90949707093 90961351041 :=
  .leaf slice bounds.1

end Direct300.S7812

namespace Direct300.S7813

def slice : Slice := ⟨26983496275, 26986794691, 90961351041, 90972994992, 11643951⟩

theorem bounds : slice.Valid ∧ slice.pages = 206151 := by decide +kernel

def plan : Schedule 26983496275 26986794691 90961351041 90972994992 :=
  .leaf slice bounds.1

end Direct300.S7813

namespace Direct300.S7814

def slice : Slice := ⟨26986794691, 26990093088, 90972994992, 90984638938, 11643946⟩

theorem bounds : slice.Valid ∧ slice.pages = 206150 := by decide +kernel

def plan : Schedule 26986794691 26990093088 90972994992 90984638938 :=
  .leaf slice bounds.1

end Direct300.S7814

namespace Direct300.S7815

def slice : Slice := ⟨26990093088, 26993391468, 90984638938, 90996282890, 11643952⟩

theorem bounds : slice.Valid ∧ slice.pages = 206149 := by decide +kernel

def plan : Schedule 26990093088 26993391468 90984638938 90996282890 :=
  .leaf slice bounds.1

end Direct300.S7815

namespace Direct300.S7816

def slice : Slice := ⟨26993391468, 26996689829, 90996282890, 91007926838, 11643948⟩

theorem bounds : slice.Valid ∧ slice.pages = 206148 := by decide +kernel

def plan : Schedule 26993391468 26996689829 90996282890 91007926838 :=
  .leaf slice bounds.1

end Direct300.S7816

namespace Direct300.S7817

def slice : Slice := ⟨26996689829, 26999988173, 91007926838, 91019570790, 11643952⟩

theorem bounds : slice.Valid ∧ slice.pages = 206147 := by decide +kernel

def plan : Schedule 26996689829 26999988173 91007926838 91019570790 :=
  .leaf slice bounds.1

end Direct300.S7817

namespace Direct300.S7818

def slice : Slice := ⟨26999988173, 27003286498, 91019570790, 91031214739, 11643949⟩

theorem bounds : slice.Valid ∧ slice.pages = 206146 := by decide +kernel

def plan : Schedule 26999988173 27003286498 91019570790 91031214739 :=
  .leaf slice bounds.1

end Direct300.S7818

namespace Direct300.S7819

def slice : Slice := ⟨27003286498, 27006584804, 91031214739, 91042858686, 11643947⟩

theorem bounds : slice.Valid ∧ slice.pages = 206145 := by decide +kernel

def plan : Schedule 27003286498 27006584804 91031214739 91042858686 :=
  .leaf slice bounds.1

end Direct300.S7819

namespace Direct300.S7820

def slice : Slice := ⟨27006584804, 27009883093, 91042858686, 91054502636, 11643950⟩

theorem bounds : slice.Valid ∧ slice.pages = 206144 := by decide +kernel

def plan : Schedule 27006584804 27009883093 91042858686 91054502636 :=
  .leaf slice bounds.1

end Direct300.S7820

namespace Direct300.S7821

def slice : Slice := ⟨27009883093, 27013181364, 91054502636, 91066146587, 11643951⟩

theorem bounds : slice.Valid ∧ slice.pages = 206142 := by decide +kernel

def plan : Schedule 27009883093 27013181364 91054502636 91066146587 :=
  .leaf slice bounds.1

end Direct300.S7821

namespace Direct300.S7822

def slice : Slice := ⟨27013181364, 27016479616, 91066146587, 91077790535, 11643948⟩

theorem bounds : slice.Valid ∧ slice.pages = 206141 := by decide +kernel

def plan : Schedule 27013181364 27016479616 91066146587 91077790535 :=
  .leaf slice bounds.1

end Direct300.S7822

namespace Direct300.S7823

def slice : Slice := ⟨27016479616, 27019777850, 91077790535, 91089434483, 11643948⟩

theorem bounds : slice.Valid ∧ slice.pages = 206140 := by decide +kernel

def plan : Schedule 27016479616 27019777850 91077790535 91089434483 :=
  .leaf slice bounds.1

end Direct300.S7823

namespace Direct300.S7824

def slice : Slice := ⟨27019777850, 27023076066, 91089434483, 91101078433, 11643950⟩

theorem bounds : slice.Valid ∧ slice.pages = 206139 := by decide +kernel

def plan : Schedule 27019777850 27023076066 91089434483 91101078433 :=
  .leaf slice bounds.1

end Direct300.S7824

namespace Direct300.S7825

def slice : Slice := ⟨27023076066, 27026374264, 91101078433, 91112722383, 11643950⟩

theorem bounds : slice.Valid ∧ slice.pages = 206138 := by decide +kernel

def plan : Schedule 27023076066 27026374264 91101078433 91112722383 :=
  .leaf slice bounds.1

end Direct300.S7825

namespace Direct300.S7826

def slice : Slice := ⟨27026374264, 27029672444, 91112722383, 91124366332, 11643949⟩

theorem bounds : slice.Valid ∧ slice.pages = 206137 := by decide +kernel

def plan : Schedule 27026374264 27029672444 91112722383 91124366332 :=
  .leaf slice bounds.1

end Direct300.S7826

namespace Direct300.S7827

def slice : Slice := ⟨27029672444, 27032970606, 91124366332, 91136010283, 11643951⟩

theorem bounds : slice.Valid ∧ slice.pages = 206136 := by decide +kernel

def plan : Schedule 27029672444 27032970606 91124366332 91136010283 :=
  .leaf slice bounds.1

end Direct300.S7827

namespace Direct300.S7828

def slice : Slice := ⟨27032970606, 27036268749, 91136010283, 91147654231, 11643948⟩

theorem bounds : slice.Valid ∧ slice.pages = 206134 := by decide +kernel

def plan : Schedule 27032970606 27036268749 91136010283 91147654231 :=
  .leaf slice bounds.1

end Direct300.S7828

namespace Direct300.S7829

def slice : Slice := ⟨27036268749, 27039566875, 91147654231, 91159298182, 11643951⟩

theorem bounds : slice.Valid ∧ slice.pages = 206133 := by decide +kernel

def plan : Schedule 27036268749 27039566875 91147654231 91159298182 :=
  .leaf slice bounds.1

end Direct300.S7829

namespace Direct300.S7830

def slice : Slice := ⟨27039566875, 27042864982, 91159298182, 91170942131, 11643949⟩

theorem bounds : slice.Valid ∧ slice.pages = 206132 := by decide +kernel

def plan : Schedule 27039566875 27042864982 91159298182 91170942131 :=
  .leaf slice bounds.1

end Direct300.S7830

namespace Direct300.S7831

def slice : Slice := ⟨27042864982, 27046163071, 91170942131, 91182586079, 11643948⟩

theorem bounds : slice.Valid ∧ slice.pages = 206131 := by decide +kernel

def plan : Schedule 27042864982 27046163071 91170942131 91182586079 :=
  .leaf slice bounds.1

end Direct300.S7831

namespace Direct300.S7832

def slice : Slice := ⟨27046163071, 27049461142, 91182586079, 91194230029, 11643950⟩

theorem bounds : slice.Valid ∧ slice.pages = 206130 := by decide +kernel

def plan : Schedule 27046163071 27049461142 91182586079 91194230029 :=
  .leaf slice bounds.1

end Direct300.S7832

namespace Direct300.S7833

def slice : Slice := ⟨27049461142, 27052759195, 91194230029, 91205873979, 11643950⟩

theorem bounds : slice.Valid ∧ slice.pages = 206129 := by decide +kernel

def plan : Schedule 27049461142 27052759195 91194230029 91205873979 :=
  .leaf slice bounds.1

end Direct300.S7833

namespace Direct300.S7834

def slice : Slice := ⟨27052759195, 27056057230, 91205873979, 91217517929, 11643950⟩

theorem bounds : slice.Valid ∧ slice.pages = 206128 := by decide +kernel

def plan : Schedule 27052759195 27056057230 91205873979 91217517929 :=
  .leaf slice bounds.1

end Direct300.S7834

namespace Direct300.S7835

def slice : Slice := ⟨27056057230, 27059355246, 91217517929, 91229161877, 11643948⟩

theorem bounds : slice.Valid ∧ slice.pages = 206126 := by decide +kernel

def plan : Schedule 27056057230 27059355246 91217517929 91229161877 :=
  .leaf slice bounds.1

end Direct300.S7835

namespace Direct300.S7836

def slice : Slice := ⟨27059355246, 27062653245, 91229161877, 91240805828, 11643951⟩

theorem bounds : slice.Valid ∧ slice.pages = 206125 := by decide +kernel

def plan : Schedule 27059355246 27062653245 91229161877 91240805828 :=
  .leaf slice bounds.1

end Direct300.S7836

namespace Direct300.S7837

def slice : Slice := ⟨27062653245, 27065951225, 91240805828, 91252449776, 11643948⟩

theorem bounds : slice.Valid ∧ slice.pages = 206124 := by decide +kernel

def plan : Schedule 27062653245 27065951225 91240805828 91252449776 :=
  .leaf slice bounds.1

end Direct300.S7837

namespace Direct300.S7838

def slice : Slice := ⟨27065951225, 27069249187, 91252449776, 91264093725, 11643949⟩

theorem bounds : slice.Valid ∧ slice.pages = 206123 := by decide +kernel

def plan : Schedule 27065951225 27069249187 91252449776 91264093725 :=
  .leaf slice bounds.1

end Direct300.S7838

namespace Direct300.S7839

def slice : Slice := ⟨27069249187, 27072547132, 91264093725, 91275737677, 11643952⟩

theorem bounds : slice.Valid ∧ slice.pages = 206122 := by decide +kernel

def plan : Schedule 27069249187 27072547132 91264093725 91275737677 :=
  .leaf slice bounds.1

end Direct300.S7839

namespace Direct300.S7840

def slice : Slice := ⟨27072547132, 27075845058, 91275737677, 91287381626, 11643949⟩

theorem bounds : slice.Valid ∧ slice.pages = 206121 := by decide +kernel

def plan : Schedule 27072547132 27075845058 91275737677 91287381626 :=
  .leaf slice bounds.1

end Direct300.S7840

namespace Direct300.S7841

def slice : Slice := ⟨27075845058, 27079142966, 91287381626, 91299025576, 11643950⟩

theorem bounds : slice.Valid ∧ slice.pages = 206120 := by decide +kernel

def plan : Schedule 27075845058 27079142966 91287381626 91299025576 :=
  .leaf slice bounds.1

end Direct300.S7841

namespace Direct300.S7842

def slice : Slice := ⟨27079142966, 27082440855, 91299025576, 91310669523, 11643947⟩

theorem bounds : slice.Valid ∧ slice.pages = 206119 := by decide +kernel

def plan : Schedule 27079142966 27082440855 91299025576 91310669523 :=
  .leaf slice bounds.1

end Direct300.S7842

namespace Direct300.S7843

def slice : Slice := ⟨27082440855, 27085738727, 91310669523, 91322313473, 11643950⟩

theorem bounds : slice.Valid ∧ slice.pages = 206117 := by decide +kernel

def plan : Schedule 27082440855 27085738727 91310669523 91322313473 :=
  .leaf slice bounds.1

end Direct300.S7843

namespace Direct300.S7844

def slice : Slice := ⟨27085738727, 27089036581, 91322313473, 91333957424, 11643951⟩

theorem bounds : slice.Valid ∧ slice.pages = 206116 := by decide +kernel

def plan : Schedule 27085738727 27089036581 91322313473 91333957424 :=
  .leaf slice bounds.1

end Direct300.S7844

namespace Direct300.S7845

def slice : Slice := ⟨27089036581, 27092334416, 91333957424, 91345601371, 11643947⟩

theorem bounds : slice.Valid ∧ slice.pages = 206115 := by decide +kernel

def plan : Schedule 27089036581 27092334416 91333957424 91345601371 :=
  .leaf slice bounds.1

end Direct300.S7845

namespace Direct300.S7846

def slice : Slice := ⟨27092334416, 27095632234, 91345601371, 91357245322, 11643951⟩

theorem bounds : slice.Valid ∧ slice.pages = 206114 := by decide +kernel

def plan : Schedule 27092334416 27095632234 91345601371 91357245322 :=
  .leaf slice bounds.1

end Direct300.S7846

namespace Direct300.S7847

def slice : Slice := ⟨27095632234, 27098930033, 91357245322, 91368889271, 11643949⟩

theorem bounds : slice.Valid ∧ slice.pages = 206113 := by decide +kernel

def plan : Schedule 27095632234 27098930033 91357245322 91368889271 :=
  .leaf slice bounds.1

end Direct300.S7847

namespace Direct300.S7848

def slice : Slice := ⟨27098930033, 27102227814, 91368889271, 91380533219, 11643948⟩

theorem bounds : slice.Valid ∧ slice.pages = 206112 := by decide +kernel

def plan : Schedule 27098930033 27102227814 91368889271 91380533219 :=
  .leaf slice bounds.1

end Direct300.S7848

namespace Direct300.S7849

def slice : Slice := ⟨27102227814, 27105525577, 91380533219, 91392177168, 11643949⟩

theorem bounds : slice.Valid ∧ slice.pages = 206111 := by decide +kernel

def plan : Schedule 27102227814 27105525577 91380533219 91392177168 :=
  .leaf slice bounds.1

end Direct300.S7849

namespace Direct300.S7850

def slice : Slice := ⟨27105525577, 27108823322, 91392177168, 91403821117, 11643949⟩

theorem bounds : slice.Valid ∧ slice.pages = 206110 := by decide +kernel

def plan : Schedule 27105525577 27108823322 91392177168 91403821117 :=
  .leaf slice bounds.1

end Direct300.S7850

namespace Direct300.S7851

def slice : Slice := ⟨27108823322, 27112121049, 91403821117, 91415465067, 11643950⟩

theorem bounds : slice.Valid ∧ slice.pages = 206108 := by decide +kernel

def plan : Schedule 27108823322 27112121049 91403821117 91415465067 :=
  .leaf slice bounds.1

end Direct300.S7851

namespace Direct300.S7852

def slice : Slice := ⟨27112121049, 27115418758, 91415465067, 91427109016, 11643949⟩

theorem bounds : slice.Valid ∧ slice.pages = 206107 := by decide +kernel

def plan : Schedule 27112121049 27115418758 91415465067 91427109016 :=
  .leaf slice bounds.1

end Direct300.S7852

namespace Direct300.S7853

def slice : Slice := ⟨27115418758, 27118716449, 91427109016, 91438752966, 11643950⟩

theorem bounds : slice.Valid ∧ slice.pages = 206106 := by decide +kernel

def plan : Schedule 27115418758 27118716449 91427109016 91438752966 :=
  .leaf slice bounds.1

end Direct300.S7853

namespace Direct300.S7854

def slice : Slice := ⟨27118716449, 27122014122, 91438752966, 91450396916, 11643950⟩

theorem bounds : slice.Valid ∧ slice.pages = 206105 := by decide +kernel

def plan : Schedule 27118716449 27122014122 91438752966 91450396916 :=
  .leaf slice bounds.1

end Direct300.S7854

namespace Direct300.S7855

def slice : Slice := ⟨27122014122, 27125311777, 91450396916, 91462040867, 11643951⟩

theorem bounds : slice.Valid ∧ slice.pages = 206104 := by decide +kernel

def plan : Schedule 27122014122 27125311777 91450396916 91462040867 :=
  .leaf slice bounds.1

end Direct300.S7855

namespace Direct300.S7856

def slice : Slice := ⟨27125311777, 27128609413, 91462040867, 91473684814, 11643947⟩

theorem bounds : slice.Valid ∧ slice.pages = 206103 := by decide +kernel

def plan : Schedule 27125311777 27128609413 91462040867 91473684814 :=
  .leaf slice bounds.1

end Direct300.S7856

namespace Direct300.S7857

def slice : Slice := ⟨27128609413, 27131907032, 91473684814, 91485328765, 11643951⟩

theorem bounds : slice.Valid ∧ slice.pages = 206102 := by decide +kernel

def plan : Schedule 27128609413 27131907032 91473684814 91485328765 :=
  .leaf slice bounds.1

end Direct300.S7857

namespace Direct300.S7858

def slice : Slice := ⟨27131907032, 27135204632, 91485328765, 91496972712, 11643947⟩

theorem bounds : slice.Valid ∧ slice.pages = 206100 := by decide +kernel

def plan : Schedule 27131907032 27135204632 91485328765 91496972712 :=
  .leaf slice bounds.1

end Direct300.S7858

namespace Direct300.S7859

def slice : Slice := ⟨27135204632, 27138502215, 91496972712, 91508616664, 11643952⟩

theorem bounds : slice.Valid ∧ slice.pages = 206099 := by decide +kernel

def plan : Schedule 27135204632 27138502215 91496972712 91508616664 :=
  .leaf slice bounds.1

end Direct300.S7859

namespace Direct300.S7860

def slice : Slice := ⟨27138502215, 27141799779, 91508616664, 91520260613, 11643949⟩

theorem bounds : slice.Valid ∧ slice.pages = 206098 := by decide +kernel

def plan : Schedule 27138502215 27141799779 91508616664 91520260613 :=
  .leaf slice bounds.1

end Direct300.S7860

namespace Direct300.S7861

def slice : Slice := ⟨27141799779, 27145097325, 91520260613, 91531904561, 11643948⟩

theorem bounds : slice.Valid ∧ slice.pages = 206097 := by decide +kernel

def plan : Schedule 27141799779 27145097325 91520260613 91531904561 :=
  .leaf slice bounds.1

end Direct300.S7861

namespace Direct300.S7862

def slice : Slice := ⟨27145097325, 27148394854, 91531904561, 91543548513, 11643952⟩

theorem bounds : slice.Valid ∧ slice.pages = 206096 := by decide +kernel

def plan : Schedule 27145097325 27148394854 91531904561 91543548513 :=
  .leaf slice bounds.1

end Direct300.S7862

namespace Direct300.S7863

def slice : Slice := ⟨27148394854, 27151692364, 91543548513, 91555192462, 11643949⟩

theorem bounds : slice.Valid ∧ slice.pages = 206095 := by decide +kernel

def plan : Schedule 27148394854 27151692364 91543548513 91555192462 :=
  .leaf slice bounds.1

end Direct300.S7863

namespace Direct300.S7864

def slice : Slice := ⟨27151692364, 27154989856, 91555192462, 91566836411, 11643949⟩

theorem bounds : slice.Valid ∧ slice.pages = 206094 := by decide +kernel

def plan : Schedule 27151692364 27154989856 91555192462 91566836411 :=
  .leaf slice bounds.1

end Direct300.S7864

namespace Direct300.S7865

def slice : Slice := ⟨27154989856, 27158287330, 91566836411, 91578480359, 11643948⟩

theorem bounds : slice.Valid ∧ slice.pages = 206093 := by decide +kernel

def plan : Schedule 27154989856 27158287330 91566836411 91578480359 :=
  .leaf slice bounds.1

end Direct300.S7865

namespace Direct300.S7866

def slice : Slice := ⟨27158287330, 27161584786, 91578480359, 91590124309, 11643950⟩

theorem bounds : slice.Valid ∧ slice.pages = 206091 := by decide +kernel

def plan : Schedule 27158287330 27161584786 91578480359 91590124309 :=
  .leaf slice bounds.1

end Direct300.S7866

namespace Direct300.S7867

def slice : Slice := ⟨27161584786, 27164882224, 91590124309, 91601768258, 11643949⟩

theorem bounds : slice.Valid ∧ slice.pages = 206090 := by decide +kernel

def plan : Schedule 27161584786 27164882224 91590124309 91601768258 :=
  .leaf slice bounds.1

end Direct300.S7867

namespace Direct300.S7868

def slice : Slice := ⟨27164882224, 27168179644, 91601768258, 91613412208, 11643950⟩

theorem bounds : slice.Valid ∧ slice.pages = 206089 := by decide +kernel

def plan : Schedule 27164882224 27168179644 91601768258 91613412208 :=
  .leaf slice bounds.1

end Direct300.S7868

namespace Direct300.S7869

def slice : Slice := ⟨27168179644, 27171477046, 91613412208, 91625056157, 11643949⟩

theorem bounds : slice.Valid ∧ slice.pages = 206088 := by decide +kernel

def plan : Schedule 27168179644 27171477046 91613412208 91625056157 :=
  .leaf slice bounds.1

end Direct300.S7869

namespace Direct300.S7870

def slice : Slice := ⟨27171477046, 27174774430, 91625056157, 91636700107, 11643950⟩

theorem bounds : slice.Valid ∧ slice.pages = 206087 := by decide +kernel

def plan : Schedule 27171477046 27174774430 91625056157 91636700107 :=
  .leaf slice bounds.1

end Direct300.S7870

namespace Direct300.S7871

def slice : Slice := ⟨27174774430, 27178071796, 91636700107, 91648344057, 11643950⟩

theorem bounds : slice.Valid ∧ slice.pages = 206086 := by decide +kernel

def plan : Schedule 27174774430 27178071796 91636700107 91648344057 :=
  .leaf slice bounds.1

end Direct300.S7871

namespace Direct300.S7872

def slice : Slice := ⟨27178071796, 27181369144, 91648344057, 91659988007, 11643950⟩

theorem bounds : slice.Valid ∧ slice.pages = 206085 := by decide +kernel

def plan : Schedule 27178071796 27181369144 91648344057 91659988007 :=
  .leaf slice bounds.1

end Direct300.S7872

namespace Direct300.S7873

def slice : Slice := ⟨27181369144, 27184666473, 91659988007, 91671631953, 11643946⟩

theorem bounds : slice.Valid ∧ slice.pages = 206084 := by decide +kernel

def plan : Schedule 27181369144 27184666473 91659988007 91671631953 :=
  .leaf slice bounds.1

end Direct300.S7873

namespace Direct300.S7874

def slice : Slice := ⟨27184666473, 27187963785, 91671631953, 91683275903, 11643950⟩

theorem bounds : slice.Valid ∧ slice.pages = 206082 := by decide +kernel

def plan : Schedule 27184666473 27187963785 91671631953 91683275903 :=
  .leaf slice bounds.1

end Direct300.S7874

namespace Direct300.S7875

def slice : Slice := ⟨27187963785, 27191261079, 91683275903, 91694919853, 11643950⟩

theorem bounds : slice.Valid ∧ slice.pages = 206081 := by decide +kernel

def plan : Schedule 27187963785 27191261079 91683275903 91694919853 :=
  .leaf slice bounds.1

end Direct300.S7875

namespace Direct300.S7876

def slice : Slice := ⟨27191261079, 27194558355, 91694919853, 91706563804, 11643951⟩

theorem bounds : slice.Valid ∧ slice.pages = 206080 := by decide +kernel

def plan : Schedule 27191261079 27194558355 91694919853 91706563804 :=
  .leaf slice bounds.1

end Direct300.S7876

namespace Direct300.S7877

def slice : Slice := ⟨27194558355, 27197855612, 91706563804, 91718207751, 11643947⟩

theorem bounds : slice.Valid ∧ slice.pages = 206079 := by decide +kernel

def plan : Schedule 27194558355 27197855612 91706563804 91718207751 :=
  .leaf slice bounds.1

end Direct300.S7877

namespace Direct300.S7878

def slice : Slice := ⟨27197855612, 27201152852, 91718207751, 91729851702, 11643951⟩

theorem bounds : slice.Valid ∧ slice.pages = 206078 := by decide +kernel

def plan : Schedule 27197855612 27201152852 91718207751 91729851702 :=
  .leaf slice bounds.1

end Direct300.S7878

namespace Direct300.S7879

def slice : Slice := ⟨27201152852, 27204450074, 91729851702, 91741495652, 11643950⟩

theorem bounds : slice.Valid ∧ slice.pages = 206077 := by decide +kernel

def plan : Schedule 27201152852 27204450074 91729851702 91741495652 :=
  .leaf slice bounds.1

end Direct300.S7879

namespace Direct300.S7880

def slice : Slice := ⟨27204450074, 27207747278, 91741495652, 91753139602, 11643950⟩

theorem bounds : slice.Valid ∧ slice.pages = 206076 := by decide +kernel

def plan : Schedule 27204450074 27207747278 91741495652 91753139602 :=
  .leaf slice bounds.1

end Direct300.S7880

namespace Direct300.S7881

def slice : Slice := ⟨27207747278, 27211044463, 91753139602, 91764783550, 11643948⟩

theorem bounds : slice.Valid ∧ slice.pages = 206075 := by decide +kernel

def plan : Schedule 27207747278 27211044463 91753139602 91764783550 :=
  .leaf slice bounds.1

end Direct300.S7881

namespace Direct300.S7882

def slice : Slice := ⟨27211044463, 27214341631, 91764783550, 91776427500, 11643950⟩

theorem bounds : slice.Valid ∧ slice.pages = 206073 := by decide +kernel

def plan : Schedule 27211044463 27214341631 91764783550 91776427500 :=
  .leaf slice bounds.1

end Direct300.S7882

namespace Direct300.S7883

def slice : Slice := ⟨27214341631, 27217638781, 91776427500, 91788071451, 11643951⟩

theorem bounds : slice.Valid ∧ slice.pages = 206072 := by decide +kernel

def plan : Schedule 27214341631 27217638781 91776427500 91788071451 :=
  .leaf slice bounds.1

end Direct300.S7883

namespace Direct300.S7884

def slice : Slice := ⟨27217638781, 27220935912, 91788071451, 91799715398, 11643947⟩

theorem bounds : slice.Valid ∧ slice.pages = 206071 := by decide +kernel

def plan : Schedule 27217638781 27220935912 91788071451 91799715398 :=
  .leaf slice bounds.1

end Direct300.S7884

namespace Direct300.S7885

def slice : Slice := ⟨27220935912, 27224233026, 91799715398, 91811359347, 11643949⟩

theorem bounds : slice.Valid ∧ slice.pages = 206070 := by decide +kernel

def plan : Schedule 27220935912 27224233026 91799715398 91811359347 :=
  .leaf slice bounds.1

end Direct300.S7885

namespace Direct300.S7886

def slice : Slice := ⟨27224233026, 27227530122, 91811359347, 91823003299, 11643952⟩

theorem bounds : slice.Valid ∧ slice.pages = 206069 := by decide +kernel

def plan : Schedule 27224233026 27227530122 91811359347 91823003299 :=
  .leaf slice bounds.1

end Direct300.S7886

namespace Direct300.S7887

def slice : Slice := ⟨27227530122, 27230827199, 91823003299, 91834647247, 11643948⟩

theorem bounds : slice.Valid ∧ slice.pages = 206068 := by decide +kernel

def plan : Schedule 27227530122 27230827199 91823003299 91834647247 :=
  .leaf slice bounds.1

end Direct300.S7887

namespace Direct300.S7888

def slice : Slice := ⟨27230827199, 27234124259, 91834647247, 91846291196, 11643949⟩

theorem bounds : slice.Valid ∧ slice.pages = 206067 := by decide +kernel

def plan : Schedule 27230827199 27234124259 91834647247 91846291196 :=
  .leaf slice bounds.1

end Direct300.S7888

namespace Direct300.S7889

def slice : Slice := ⟨27234124259, 27237421301, 91846291196, 91857935147, 11643951⟩

theorem bounds : slice.Valid ∧ slice.pages = 206066 := by decide +kernel

def plan : Schedule 27234124259 27237421301 91846291196 91857935147 :=
  .leaf slice bounds.1

end Direct300.S7889

namespace Direct300.S7890

def slice : Slice := ⟨27237421301, 27240718324, 91857935147, 91869579093, 11643946⟩

theorem bounds : slice.Valid ∧ slice.pages = 206064 := by decide +kernel

def plan : Schedule 27237421301 27240718324 91857935147 91869579093 :=
  .leaf slice bounds.1

end Direct300.S7890

namespace Direct300.S7891

def slice : Slice := ⟨27240718324, 27244015330, 91869579093, 91881223044, 11643951⟩

theorem bounds : slice.Valid ∧ slice.pages = 206063 := by decide +kernel

def plan : Schedule 27240718324 27244015330 91869579093 91881223044 :=
  .leaf slice bounds.1

end Direct300.S7891

namespace Direct300.S7892

def slice : Slice := ⟨27244015330, 27247312318, 91881223044, 91892866994, 11643950⟩

theorem bounds : slice.Valid ∧ slice.pages = 206062 := by decide +kernel

def plan : Schedule 27244015330 27247312318 91881223044 91892866994 :=
  .leaf slice bounds.1

end Direct300.S7892

namespace Direct300.S7893

def slice : Slice := ⟨27247312318, 27250609288, 91892866994, 91904510945, 11643951⟩

theorem bounds : slice.Valid ∧ slice.pages = 206061 := by decide +kernel

def plan : Schedule 27247312318 27250609288 91892866994 91904510945 :=
  .leaf slice bounds.1

end Direct300.S7893

namespace Direct300.S7894

def slice : Slice := ⟨27250609288, 27253906239, 91904510945, 91916154892, 11643947⟩

theorem bounds : slice.Valid ∧ slice.pages = 206060 := by decide +kernel

def plan : Schedule 27250609288 27253906239 91904510945 91916154892 :=
  .leaf slice bounds.1

end Direct300.S7894

namespace Direct300.S7895

def slice : Slice := ⟨27253906239, 27257203173, 91916154892, 91927798841, 11643949⟩

theorem bounds : slice.Valid ∧ slice.pages = 206059 := by decide +kernel

def plan : Schedule 27253906239 27257203173 91916154892 91927798841 :=
  .leaf slice bounds.1

end Direct300.S7895

namespace Direct300.S7896

def slice : Slice := ⟨27257203173, 27260500089, 91927798841, 91939442791, 11643950⟩

theorem bounds : slice.Valid ∧ slice.pages = 206058 := by decide +kernel

def plan : Schedule 27257203173 27260500089 91927798841 91939442791 :=
  .leaf slice bounds.1

end Direct300.S7896

namespace Direct300.S7897

def slice : Slice := ⟨27260500089, 27263796987, 91939442791, 91951086741, 11643950⟩

theorem bounds : slice.Valid ∧ slice.pages = 206057 := by decide +kernel

def plan : Schedule 27260500089 27263796987 91939442791 91951086741 :=
  .leaf slice bounds.1

end Direct300.S7897

namespace Direct300.S7898

def slice : Slice := ⟨27263796987, 27267093867, 91951086741, 91962730691, 11643950⟩

theorem bounds : slice.Valid ∧ slice.pages = 206055 := by decide +kernel

def plan : Schedule 27263796987 27267093867 91951086741 91962730691 :=
  .leaf slice bounds.1

end Direct300.S7898

namespace Direct300.S7899

def slice : Slice := ⟨27267093867, 27270390729, 91962730691, 91974374640, 11643949⟩

theorem bounds : slice.Valid ∧ slice.pages = 206054 := by decide +kernel

def plan : Schedule 27267093867 27270390729 91962730691 91974374640 :=
  .leaf slice bounds.1

end Direct300.S7899

namespace Direct300.S7900

def slice : Slice := ⟨27270390729, 27273687573, 91974374640, 91986018589, 11643949⟩

theorem bounds : slice.Valid ∧ slice.pages = 206053 := by decide +kernel

def plan : Schedule 27270390729 27273687573 91974374640 91986018589 :=
  .leaf slice bounds.1

end Direct300.S7900

namespace Direct300.G79

def b19 : Schedule 26943913866 27273687573 90821623650 91986018589 :=
  (.join
    (.join
      (.join
        (.join
          (.join
            (.join
              S7801.plan
              (.join S7802.plan S7803.plan))
            (.join
              S7804.plan
              (.join S7805.plan S7806.plan)))
          (.join
            (.join
              S7807.plan
              (.join S7808.plan S7809.plan))
            (.join
              S7810.plan
              (.join S7811.plan S7812.plan))))
        (.join
          (.join
            (.join
              S7813.plan
              (.join S7814.plan S7815.plan))
            (.join
              S7816.plan
              (.join S7817.plan S7818.plan)))
          (.join
            (.join
              S7819.plan
              (.join S7820.plan S7821.plan))
            (.join
              (.join S7822.plan S7823.plan)
              (.join S7824.plan S7825.plan)))))
      (.join
        (.join
          (.join
            (.join
              S7826.plan
              (.join S7827.plan S7828.plan))
            (.join
              S7829.plan
              (.join S7830.plan S7831.plan)))
          (.join
            (.join
              S7832.plan
              (.join S7833.plan S7834.plan))
            (.join
              S7835.plan
              (.join S7836.plan S7837.plan))))
        (.join
          (.join
            (.join
              S7838.plan
              (.join S7839.plan S7840.plan))
            (.join
              S7841.plan
              (.join S7842.plan S7843.plan)))
          (.join
            (.join
              S7844.plan
              (.join S7845.plan S7846.plan))
            (.join
              (.join S7847.plan S7848.plan)
              (.join S7849.plan S7850.plan))))))
    (.join
      (.join
        (.join
          (.join
            (.join
              S7851.plan
              (.join S7852.plan S7853.plan))
            (.join
              S7854.plan
              (.join S7855.plan S7856.plan)))
          (.join
            (.join
              S7857.plan
              (.join S7858.plan S7859.plan))
            (.join
              S7860.plan
              (.join S7861.plan S7862.plan))))
        (.join
          (.join
            (.join
              S7863.plan
              (.join S7864.plan S7865.plan))
            (.join
              S7866.plan
              (.join S7867.plan S7868.plan)))
          (.join
            (.join
              S7869.plan
              (.join S7870.plan S7871.plan))
            (.join
              (.join S7872.plan S7873.plan)
              (.join S7874.plan S7875.plan)))))
      (.join
        (.join
          (.join
            (.join
              S7876.plan
              (.join S7877.plan S7878.plan))
            (.join
              S7879.plan
              (.join S7880.plan S7881.plan)))
          (.join
            (.join
              S7882.plan
              (.join S7883.plan S7884.plan))
            (.join
              S7885.plan
              (.join S7886.plan S7887.plan))))
        (.join
          (.join
            (.join
              S7888.plan
              (.join S7889.plan S7890.plan))
            (.join
              S7891.plan
              (.join S7892.plan S7893.plan)))
          (.join
            (.join
              S7894.plan
              (.join S7895.plan S7896.plan))
            (.join
              (.join S7897.plan S7898.plan)
              (.join S7899.plan S7900.plan)))))))

end Direct300.G79
