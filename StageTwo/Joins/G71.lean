import Direct300.Schedule

namespace Direct300.S7001

def slice : Slice := ⟨24298944338, 24302258411, 81506464123, 81518108075, 11643952⟩

theorem bounds : slice.Valid ∧ slice.pages = 207130 := by decide +kernel

def plan : Schedule 24298944338 24302258411 81506464123 81518108075 :=
  .leaf slice bounds.1

end Direct300.S7001

namespace Direct300.S7002

def slice : Slice := ⟨24302258411, 24305572462, 81518108075, 81529752022, 11643947⟩

theorem bounds : slice.Valid ∧ slice.pages = 207129 := by decide +kernel

def plan : Schedule 24302258411 24305572462 81518108075 81529752022 :=
  .leaf slice bounds.1

end Direct300.S7002

namespace Direct300.S7003

def slice : Slice := ⟨24305572462, 24308886493, 81529752022, 81541395970, 11643948⟩

theorem bounds : slice.Valid ∧ slice.pages = 207127 := by decide +kernel

def plan : Schedule 24305572462 24308886493 81529752022 81541395970 :=
  .leaf slice bounds.1

end Direct300.S7003

namespace Direct300.S7004

def slice : Slice := ⟨24308886493, 24312200504, 81541395970, 81553039921, 11643951⟩

theorem bounds : slice.Valid ∧ slice.pages = 207126 := by decide +kernel

def plan : Schedule 24308886493 24312200504 81541395970 81553039921 :=
  .leaf slice bounds.1

end Direct300.S7004

namespace Direct300.S7005

def slice : Slice := ⟨24312200504, 24315514495, 81553039921, 81564683872, 11643951⟩

theorem bounds : slice.Valid ∧ slice.pages = 207125 := by decide +kernel

def plan : Schedule 24312200504 24315514495 81553039921 81564683872 :=
  .leaf slice bounds.1

end Direct300.S7005

namespace Direct300.S7006

def slice : Slice := ⟨24315514495, 24318828464, 81564683872, 81576327819, 11643947⟩

theorem bounds : slice.Valid ∧ slice.pages = 207124 := by decide +kernel

def plan : Schedule 24315514495 24318828464 81564683872 81576327819 :=
  .leaf slice bounds.1

end Direct300.S7006

namespace Direct300.S7007

def slice : Slice := ⟨24318828464, 24322142414, 81576327819, 81587971770, 11643951⟩

theorem bounds : slice.Valid ∧ slice.pages = 207122 := by decide +kernel

def plan : Schedule 24318828464 24322142414 81576327819 81587971770 :=
  .leaf slice bounds.1

end Direct300.S7007

namespace Direct300.S7008

def slice : Slice := ⟨24322142414, 24325456343, 81587971770, 81599615721, 11643951⟩

theorem bounds : slice.Valid ∧ slice.pages = 207121 := by decide +kernel

def plan : Schedule 24322142414 24325456343 81587971770 81599615721 :=
  .leaf slice bounds.1

end Direct300.S7008

namespace Direct300.S7009

def slice : Slice := ⟨24325456343, 24328770251, 81599615721, 81611259668, 11643947⟩

theorem bounds : slice.Valid ∧ slice.pages = 207120 := by decide +kernel

def plan : Schedule 24325456343 24328770251 81599615721 81611259668 :=
  .leaf slice bounds.1

end Direct300.S7009

namespace Direct300.S7010

def slice : Slice := ⟨24328770251, 24332084139, 81611259668, 81622903618, 11643950⟩

theorem bounds : slice.Valid ∧ slice.pages = 207118 := by decide +kernel

def plan : Schedule 24328770251 24332084139 81611259668 81622903618 :=
  .leaf slice bounds.1

end Direct300.S7010

namespace Direct300.S7011

def slice : Slice := ⟨24332084139, 24335398007, 81622903618, 81634547568, 11643950⟩

theorem bounds : slice.Valid ∧ slice.pages = 207117 := by decide +kernel

def plan : Schedule 24332084139 24335398007 81622903618 81634547568 :=
  .leaf slice bounds.1

end Direct300.S7011

namespace Direct300.S7012

def slice : Slice := ⟨24335398007, 24338711854, 81634547568, 81646191517, 11643949⟩

theorem bounds : slice.Valid ∧ slice.pages = 207116 := by decide +kernel

def plan : Schedule 24335398007 24338711854 81634547568 81646191517 :=
  .leaf slice bounds.1

end Direct300.S7012

namespace Direct300.S7013

def slice : Slice := ⟨24338711854, 24342025681, 81646191517, 81657835468, 11643951⟩

theorem bounds : slice.Valid ∧ slice.pages = 207115 := by decide +kernel

def plan : Schedule 24338711854 24342025681 81646191517 81657835468 :=
  .leaf slice bounds.1

end Direct300.S7013

namespace Direct300.S7014

def slice : Slice := ⟨24342025681, 24345339487, 81657835468, 81669479417, 11643949⟩

theorem bounds : slice.Valid ∧ slice.pages = 207113 := by decide +kernel

def plan : Schedule 24342025681 24345339487 81657835468 81669479417 :=
  .leaf slice bounds.1

end Direct300.S7014

namespace Direct300.S7015

def slice : Slice := ⟨24345339487, 24348653273, 81669479417, 81681123367, 11643950⟩

theorem bounds : slice.Valid ∧ slice.pages = 207112 := by decide +kernel

def plan : Schedule 24345339487 24348653273 81669479417 81681123367 :=
  .leaf slice bounds.1

end Direct300.S7015

namespace Direct300.S7016

def slice : Slice := ⟨24348653273, 24351967038, 81681123367, 81692767314, 11643947⟩

theorem bounds : slice.Valid ∧ slice.pages = 207111 := by decide +kernel

def plan : Schedule 24348653273 24351967038 81681123367 81692767314 :=
  .leaf slice bounds.1

end Direct300.S7016

namespace Direct300.S7017

def slice : Slice := ⟨24351967038, 24355280783, 81692767314, 81704411263, 11643949⟩

theorem bounds : slice.Valid ∧ slice.pages = 207110 := by decide +kernel

def plan : Schedule 24351967038 24355280783 81692767314 81704411263 :=
  .leaf slice bounds.1

end Direct300.S7017

namespace Direct300.S7018

def slice : Slice := ⟨24355280783, 24358594508, 81704411263, 81716055215, 11643952⟩

theorem bounds : slice.Valid ∧ slice.pages = 207108 := by decide +kernel

def plan : Schedule 24355280783 24358594508 81704411263 81716055215 :=
  .leaf slice bounds.1

end Direct300.S7018

namespace Direct300.S7019

def slice : Slice := ⟨24358594508, 24361908212, 81716055215, 81727699164, 11643949⟩

theorem bounds : slice.Valid ∧ slice.pages = 207107 := by decide +kernel

def plan : Schedule 24358594508 24361908212 81716055215 81727699164 :=
  .leaf slice bounds.1

end Direct300.S7019

namespace Direct300.S7020

def slice : Slice := ⟨24361908212, 24365221895, 81727699164, 81739343110, 11643946⟩

theorem bounds : slice.Valid ∧ slice.pages = 207106 := by decide +kernel

def plan : Schedule 24361908212 24365221895 81727699164 81739343110 :=
  .leaf slice bounds.1

end Direct300.S7020

namespace Direct300.S7021

def slice : Slice := ⟨24365221895, 24368535559, 81739343110, 81750987062, 11643952⟩

theorem bounds : slice.Valid ∧ slice.pages = 207104 := by decide +kernel

def plan : Schedule 24365221895 24368535559 81739343110 81750987062 :=
  .leaf slice bounds.1

end Direct300.S7021

namespace Direct300.S7022

def slice : Slice := ⟨24368535559, 24371849202, 81750987062, 81762631012, 11643950⟩

theorem bounds : slice.Valid ∧ slice.pages = 207103 := by decide +kernel

def plan : Schedule 24368535559 24371849202 81750987062 81762631012 :=
  .leaf slice bounds.1

end Direct300.S7022

namespace Direct300.S7023

def slice : Slice := ⟨24371849202, 24375162824, 81762631012, 81774274959, 11643947⟩

theorem bounds : slice.Valid ∧ slice.pages = 207102 := by decide +kernel

def plan : Schedule 24371849202 24375162824 81762631012 81774274959 :=
  .leaf slice bounds.1

end Direct300.S7023

namespace Direct300.S7024

def slice : Slice := ⟨24375162824, 24378476426, 81774274959, 81785918909, 11643950⟩

theorem bounds : slice.Valid ∧ slice.pages = 207101 := by decide +kernel

def plan : Schedule 24375162824 24378476426 81774274959 81785918909 :=
  .leaf slice bounds.1

end Direct300.S7024

namespace Direct300.S7025

def slice : Slice := ⟨24378476426, 24381790008, 81785918909, 81797562859, 11643950⟩

theorem bounds : slice.Valid ∧ slice.pages = 207099 := by decide +kernel

def plan : Schedule 24378476426 24381790008 81785918909 81797562859 :=
  .leaf slice bounds.1

end Direct300.S7025

namespace Direct300.S7026

def slice : Slice := ⟨24381790008, 24385103569, 81797562859, 81809206807, 11643948⟩

theorem bounds : slice.Valid ∧ slice.pages = 207098 := by decide +kernel

def plan : Schedule 24381790008 24385103569 81797562859 81809206807 :=
  .leaf slice bounds.1

end Direct300.S7026

namespace Direct300.S7027

def slice : Slice := ⟨24385103569, 24388417110, 81809206807, 81820850757, 11643950⟩

theorem bounds : slice.Valid ∧ slice.pages = 207097 := by decide +kernel

def plan : Schedule 24385103569 24388417110 81809206807 81820850757 :=
  .leaf slice bounds.1

end Direct300.S7027

namespace Direct300.S7028

def slice : Slice := ⟨24388417110, 24391730631, 81820850757, 81832494708, 11643951⟩

theorem bounds : slice.Valid ∧ slice.pages = 207096 := by decide +kernel

def plan : Schedule 24388417110 24391730631 81820850757 81832494708 :=
  .leaf slice bounds.1

end Direct300.S7028

namespace Direct300.S7029

def slice : Slice := ⟨24391730631, 24395044131, 81832494708, 81844138657, 11643949⟩

theorem bounds : slice.Valid ∧ slice.pages = 207094 := by decide +kernel

def plan : Schedule 24391730631 24395044131 81832494708 81844138657 :=
  .leaf slice bounds.1

end Direct300.S7029

namespace Direct300.S7030

def slice : Slice := ⟨24395044131, 24398357611, 81844138657, 81855782607, 11643950⟩

theorem bounds : slice.Valid ∧ slice.pages = 207093 := by decide +kernel

def plan : Schedule 24395044131 24398357611 81844138657 81855782607 :=
  .leaf slice bounds.1

end Direct300.S7030

namespace Direct300.S7031

def slice : Slice := ⟨24398357611, 24401671070, 81855782607, 81867426556, 11643949⟩

theorem bounds : slice.Valid ∧ slice.pages = 207092 := by decide +kernel

def plan : Schedule 24398357611 24401671070 81855782607 81867426556 :=
  .leaf slice bounds.1

end Direct300.S7031

namespace Direct300.S7032

def slice : Slice := ⟨24401671070, 24404984509, 81867426556, 81879070505, 11643949⟩

theorem bounds : slice.Valid ∧ slice.pages = 207090 := by decide +kernel

def plan : Schedule 24401671070 24404984509 81867426556 81879070505 :=
  .leaf slice bounds.1

end Direct300.S7032

namespace Direct300.S7033

def slice : Slice := ⟨24404984509, 24408297928, 81879070505, 81890714456, 11643951⟩

theorem bounds : slice.Valid ∧ slice.pages = 207089 := by decide +kernel

def plan : Schedule 24404984509 24408297928 81879070505 81890714456 :=
  .leaf slice bounds.1

end Direct300.S7033

namespace Direct300.S7034

def slice : Slice := ⟨24408297928, 24411611326, 81890714456, 81902358404, 11643948⟩

theorem bounds : slice.Valid ∧ slice.pages = 207088 := by decide +kernel

def plan : Schedule 24408297928 24411611326 81890714456 81902358404 :=
  .leaf slice bounds.1

end Direct300.S7034

namespace Direct300.S7035

def slice : Slice := ⟨24411611326, 24414924704, 81902358404, 81914002354, 11643950⟩

theorem bounds : slice.Valid ∧ slice.pages = 207087 := by decide +kernel

def plan : Schedule 24411611326 24414924704 81902358404 81914002354 :=
  .leaf slice bounds.1

end Direct300.S7035

namespace Direct300.S7036

def slice : Slice := ⟨24414924704, 24418238061, 81914002354, 81925646301, 11643947⟩

theorem bounds : slice.Valid ∧ slice.pages = 207085 := by decide +kernel

def plan : Schedule 24414924704 24418238061 81914002354 81925646301 :=
  .leaf slice bounds.1

end Direct300.S7036

namespace Direct300.S7037

def slice : Slice := ⟨24418238061, 24421551398, 81925646301, 81937290251, 11643950⟩

theorem bounds : slice.Valid ∧ slice.pages = 207084 := by decide +kernel

def plan : Schedule 24418238061 24421551398 81925646301 81937290251 :=
  .leaf slice bounds.1

end Direct300.S7037

namespace Direct300.S7038

def slice : Slice := ⟨24421551398, 24424864715, 81937290251, 81948934200, 11643949⟩

theorem bounds : slice.Valid ∧ slice.pages = 207083 := by decide +kernel

def plan : Schedule 24421551398 24424864715 81937290251 81948934200 :=
  .leaf slice bounds.1

end Direct300.S7038

namespace Direct300.S7039

def slice : Slice := ⟨24424864715, 24428178012, 81948934200, 81960578151, 11643951⟩

theorem bounds : slice.Valid ∧ slice.pages = 207082 := by decide +kernel

def plan : Schedule 24424864715 24428178012 81948934200 81960578151 :=
  .leaf slice bounds.1

end Direct300.S7039

namespace Direct300.S7040

def slice : Slice := ⟨24428178012, 24431491288, 81960578151, 81972222101, 11643950⟩

theorem bounds : slice.Valid ∧ slice.pages = 207080 := by decide +kernel

def plan : Schedule 24428178012 24431491288 81960578151 81972222101 :=
  .leaf slice bounds.1

end Direct300.S7040

namespace Direct300.S7041

def slice : Slice := ⟨24431491288, 24434804544, 81972222101, 81983866051, 11643950⟩

theorem bounds : slice.Valid ∧ slice.pages = 207079 := by decide +kernel

def plan : Schedule 24431491288 24434804544 81972222101 81983866051 :=
  .leaf slice bounds.1

end Direct300.S7041

namespace Direct300.S7042

def slice : Slice := ⟨24434804544, 24438117779, 81983866051, 81995509999, 11643948⟩

theorem bounds : slice.Valid ∧ slice.pages = 207078 := by decide +kernel

def plan : Schedule 24434804544 24438117779 81983866051 81995509999 :=
  .leaf slice bounds.1

end Direct300.S7042

namespace Direct300.S7043

def slice : Slice := ⟨24438117779, 24441430994, 81995509999, 82007153948, 11643949⟩

theorem bounds : slice.Valid ∧ slice.pages = 207076 := by decide +kernel

def plan : Schedule 24438117779 24441430994 81995509999 82007153948 :=
  .leaf slice bounds.1

end Direct300.S7043

namespace Direct300.S7044

def slice : Slice := ⟨24441430994, 24444744189, 82007153948, 82018797899, 11643951⟩

theorem bounds : slice.Valid ∧ slice.pages = 207075 := by decide +kernel

def plan : Schedule 24441430994 24444744189 82007153948 82018797899 :=
  .leaf slice bounds.1

end Direct300.S7044

namespace Direct300.S7045

def slice : Slice := ⟨24444744189, 24448057363, 82018797899, 82030441847, 11643948⟩

theorem bounds : slice.Valid ∧ slice.pages = 207074 := by decide +kernel

def plan : Schedule 24444744189 24448057363 82018797899 82030441847 :=
  .leaf slice bounds.1

end Direct300.S7045

namespace Direct300.S7046

def slice : Slice := ⟨24448057363, 24451370517, 82030441847, 82042085796, 11643949⟩

theorem bounds : slice.Valid ∧ slice.pages = 207073 := by decide +kernel

def plan : Schedule 24448057363 24451370517 82030441847 82042085796 :=
  .leaf slice bounds.1

end Direct300.S7046

namespace Direct300.S7047

def slice : Slice := ⟨24451370517, 24454683651, 82042085796, 82053729747, 11643951⟩

theorem bounds : slice.Valid ∧ slice.pages = 207071 := by decide +kernel

def plan : Schedule 24451370517 24454683651 82042085796 82053729747 :=
  .leaf slice bounds.1

end Direct300.S7047

namespace Direct300.S7048

def slice : Slice := ⟨24454683651, 24457996764, 82053729747, 82065373695, 11643948⟩

theorem bounds : slice.Valid ∧ slice.pages = 207070 := by decide +kernel

def plan : Schedule 24454683651 24457996764 82053729747 82065373695 :=
  .leaf slice bounds.1

end Direct300.S7048

namespace Direct300.S7049

def slice : Slice := ⟨24457996764, 24461309857, 82065373695, 82077017644, 11643949⟩

theorem bounds : slice.Valid ∧ slice.pages = 207069 := by decide +kernel

def plan : Schedule 24457996764 24461309857 82065373695 82077017644 :=
  .leaf slice bounds.1

end Direct300.S7049

namespace Direct300.S7050

def slice : Slice := ⟨24461309857, 24464622930, 82077017644, 82088661594, 11643950⟩

theorem bounds : slice.Valid ∧ slice.pages = 207068 := by decide +kernel

def plan : Schedule 24461309857 24464622930 82077017644 82088661594 :=
  .leaf slice bounds.1

end Direct300.S7050

namespace Direct300.S7051

def slice : Slice := ⟨24464622930, 24467935982, 82088661594, 82100305542, 11643948⟩

theorem bounds : slice.Valid ∧ slice.pages = 207066 := by decide +kernel

def plan : Schedule 24464622930 24467935982 82088661594 82100305542 :=
  .leaf slice bounds.1

end Direct300.S7051

namespace Direct300.S7052

def slice : Slice := ⟨24467935982, 24471249015, 82100305542, 82111949495, 11643953⟩

theorem bounds : slice.Valid ∧ slice.pages = 207065 := by decide +kernel

def plan : Schedule 24467935982 24471249015 82100305542 82111949495 :=
  .leaf slice bounds.1

end Direct300.S7052

namespace Direct300.S7053

def slice : Slice := ⟨24471249015, 24474562026, 82111949495, 82123593441, 11643946⟩

theorem bounds : slice.Valid ∧ slice.pages = 207064 := by decide +kernel

def plan : Schedule 24471249015 24474562026 82111949495 82123593441 :=
  .leaf slice bounds.1

end Direct300.S7053

namespace Direct300.S7054

def slice : Slice := ⟨24474562026, 24477875018, 82123593441, 82135237392, 11643951⟩

theorem bounds : slice.Valid ∧ slice.pages = 207062 := by decide +kernel

def plan : Schedule 24474562026 24477875018 82123593441 82135237392 :=
  .leaf slice bounds.1

end Direct300.S7054

namespace Direct300.S7055

def slice : Slice := ⟨24477875018, 24481187989, 82135237392, 82146881342, 11643950⟩

theorem bounds : slice.Valid ∧ slice.pages = 207061 := by decide +kernel

def plan : Schedule 24477875018 24481187989 82135237392 82146881342 :=
  .leaf slice bounds.1

end Direct300.S7055

namespace Direct300.S7056

def slice : Slice := ⟨24481187989, 24484500940, 82146881342, 82158525291, 11643949⟩

theorem bounds : slice.Valid ∧ slice.pages = 207060 := by decide +kernel

def plan : Schedule 24481187989 24484500940 82146881342 82158525291 :=
  .leaf slice bounds.1

end Direct300.S7056

namespace Direct300.S7057

def slice : Slice := ⟨24484500940, 24487813871, 82158525291, 82170169242, 11643951⟩

theorem bounds : slice.Valid ∧ slice.pages = 207059 := by decide +kernel

def plan : Schedule 24484500940 24487813871 82158525291 82170169242 :=
  .leaf slice bounds.1

end Direct300.S7057

namespace Direct300.S7058

def slice : Slice := ⟨24487813871, 24491126781, 82170169242, 82181813190, 11643948⟩

theorem bounds : slice.Valid ∧ slice.pages = 207057 := by decide +kernel

def plan : Schedule 24487813871 24491126781 82170169242 82181813190 :=
  .leaf slice bounds.1

end Direct300.S7058

namespace Direct300.S7059

def slice : Slice := ⟨24491126781, 24494439671, 82181813190, 82193457140, 11643950⟩

theorem bounds : slice.Valid ∧ slice.pages = 207056 := by decide +kernel

def plan : Schedule 24491126781 24494439671 82181813190 82193457140 :=
  .leaf slice bounds.1

end Direct300.S7059

namespace Direct300.S7060

def slice : Slice := ⟨24494439671, 24497752541, 82193457140, 82205101090, 11643950⟩

theorem bounds : slice.Valid ∧ slice.pages = 207055 := by decide +kernel

def plan : Schedule 24494439671 24497752541 82193457140 82205101090 :=
  .leaf slice bounds.1

end Direct300.S7060

namespace Direct300.S7061

def slice : Slice := ⟨24497752541, 24501065390, 82205101090, 82216745038, 11643948⟩

theorem bounds : slice.Valid ∧ slice.pages = 207054 := by decide +kernel

def plan : Schedule 24497752541 24501065390 82205101090 82216745038 :=
  .leaf slice bounds.1

end Direct300.S7061

namespace Direct300.S7062

def slice : Slice := ⟨24501065390, 24504378219, 82216745038, 82228388987, 11643949⟩

theorem bounds : slice.Valid ∧ slice.pages = 207052 := by decide +kernel

def plan : Schedule 24501065390 24504378219 82216745038 82228388987 :=
  .leaf slice bounds.1

end Direct300.S7062

namespace Direct300.S7063

def slice : Slice := ⟨24504378219, 24507691028, 82228388987, 82240032936, 11643949⟩

theorem bounds : slice.Valid ∧ slice.pages = 207051 := by decide +kernel

def plan : Schedule 24504378219 24507691028 82228388987 82240032936 :=
  .leaf slice bounds.1

end Direct300.S7063

namespace Direct300.S7064

def slice : Slice := ⟨24507691028, 24511003817, 82240032936, 82251676888, 11643952⟩

theorem bounds : slice.Valid ∧ slice.pages = 207050 := by decide +kernel

def plan : Schedule 24507691028 24511003817 82240032936 82251676888 :=
  .leaf slice bounds.1

end Direct300.S7064

namespace Direct300.S7065

def slice : Slice := ⟨24511003817, 24514316585, 82251676888, 82263320836, 11643948⟩

theorem bounds : slice.Valid ∧ slice.pages = 207048 := by decide +kernel

def plan : Schedule 24511003817 24514316585 82251676888 82263320836 :=
  .leaf slice bounds.1

end Direct300.S7065

namespace Direct300.S7066

def slice : Slice := ⟨24514316585, 24517629333, 82263320836, 82274964784, 11643948⟩

theorem bounds : slice.Valid ∧ slice.pages = 207047 := by decide +kernel

def plan : Schedule 24514316585 24517629333 82263320836 82274964784 :=
  .leaf slice bounds.1

end Direct300.S7066

namespace Direct300.S7067

def slice : Slice := ⟨24517629333, 24520942061, 82274964784, 82286608735, 11643951⟩

theorem bounds : slice.Valid ∧ slice.pages = 207046 := by decide +kernel

def plan : Schedule 24517629333 24520942061 82274964784 82286608735 :=
  .leaf slice bounds.1

end Direct300.S7067

namespace Direct300.S7068

def slice : Slice := ⟨24520942061, 24524254768, 82286608735, 82298252683, 11643948⟩

theorem bounds : slice.Valid ∧ slice.pages = 207045 := by decide +kernel

def plan : Schedule 24520942061 24524254768 82286608735 82298252683 :=
  .leaf slice bounds.1

end Direct300.S7068

namespace Direct300.S7069

def slice : Slice := ⟨24524254768, 24527567455, 82298252683, 82309896632, 11643949⟩

theorem bounds : slice.Valid ∧ slice.pages = 207043 := by decide +kernel

def plan : Schedule 24524254768 24527567455 82298252683 82309896632 :=
  .leaf slice bounds.1

end Direct300.S7069

namespace Direct300.S7070

def slice : Slice := ⟨24527567455, 24530880122, 82309896632, 82321540581, 11643949⟩

theorem bounds : slice.Valid ∧ slice.pages = 207042 := by decide +kernel

def plan : Schedule 24527567455 24530880122 82309896632 82321540581 :=
  .leaf slice bounds.1

end Direct300.S7070

namespace Direct300.S7071

def slice : Slice := ⟨24530880122, 24534192769, 82321540581, 82333184531, 11643950⟩

theorem bounds : slice.Valid ∧ slice.pages = 207041 := by decide +kernel

def plan : Schedule 24530880122 24534192769 82321540581 82333184531 :=
  .leaf slice bounds.1

end Direct300.S7071

namespace Direct300.S7072

def slice : Slice := ⟨24534192769, 24537505396, 82333184531, 82344828482, 11643951⟩

theorem bounds : slice.Valid ∧ slice.pages = 207040 := by decide +kernel

def plan : Schedule 24534192769 24537505396 82333184531 82344828482 :=
  .leaf slice bounds.1

end Direct300.S7072

namespace Direct300.S7073

def slice : Slice := ⟨24537505396, 24540818002, 82344828482, 82356472431, 11643949⟩

theorem bounds : slice.Valid ∧ slice.pages = 207038 := by decide +kernel

def plan : Schedule 24537505396 24540818002 82344828482 82356472431 :=
  .leaf slice bounds.1

end Direct300.S7073

namespace Direct300.S7074

def slice : Slice := ⟨24540818002, 24544130588, 82356472431, 82368116380, 11643949⟩

theorem bounds : slice.Valid ∧ slice.pages = 207037 := by decide +kernel

def plan : Schedule 24540818002 24544130588 82356472431 82368116380 :=
  .leaf slice bounds.1

end Direct300.S7074

namespace Direct300.S7075

def slice : Slice := ⟨24544130588, 24547443154, 82368116380, 82379760331, 11643951⟩

theorem bounds : slice.Valid ∧ slice.pages = 207036 := by decide +kernel

def plan : Schedule 24544130588 24547443154 82368116380 82379760331 :=
  .leaf slice bounds.1

end Direct300.S7075

namespace Direct300.S7076

def slice : Slice := ⟨24547443154, 24550755699, 82379760331, 82391404278, 11643947⟩

theorem bounds : slice.Valid ∧ slice.pages = 207035 := by decide +kernel

def plan : Schedule 24547443154 24550755699 82379760331 82391404278 :=
  .leaf slice bounds.1

end Direct300.S7076

namespace Direct300.S7077

def slice : Slice := ⟨24550755699, 24554068224, 82391404278, 82403048227, 11643949⟩

theorem bounds : slice.Valid ∧ slice.pages = 207033 := by decide +kernel

def plan : Schedule 24550755699 24554068224 82391404278 82403048227 :=
  .leaf slice bounds.1

end Direct300.S7077

namespace Direct300.S7078

def slice : Slice := ⟨24554068224, 24557380729, 82403048227, 82414692176, 11643949⟩

theorem bounds : slice.Valid ∧ slice.pages = 207032 := by decide +kernel

def plan : Schedule 24554068224 24557380729 82403048227 82414692176 :=
  .leaf slice bounds.1

end Direct300.S7078

namespace Direct300.S7079

def slice : Slice := ⟨24557380729, 24560693214, 82414692176, 82426336127, 11643951⟩

theorem bounds : slice.Valid ∧ slice.pages = 207031 := by decide +kernel

def plan : Schedule 24557380729 24560693214 82414692176 82426336127 :=
  .leaf slice bounds.1

end Direct300.S7079

namespace Direct300.S7080

def slice : Slice := ⟨24560693214, 24564005679, 82426336127, 82437980077, 11643950⟩

theorem bounds : slice.Valid ∧ slice.pages = 207030 := by decide +kernel

def plan : Schedule 24560693214 24564005679 82426336127 82437980077 :=
  .leaf slice bounds.1

end Direct300.S7080

namespace Direct300.S7081

def slice : Slice := ⟨24564005679, 24567318123, 82437980077, 82449624025, 11643948⟩

theorem bounds : slice.Valid ∧ slice.pages = 207028 := by decide +kernel

def plan : Schedule 24564005679 24567318123 82437980077 82449624025 :=
  .leaf slice bounds.1

end Direct300.S7081

namespace Direct300.S7082

def slice : Slice := ⟨24567318123, 24570630547, 82449624025, 82461267974, 11643949⟩

theorem bounds : slice.Valid ∧ slice.pages = 207027 := by decide +kernel

def plan : Schedule 24567318123 24570630547 82449624025 82461267974 :=
  .leaf slice bounds.1

end Direct300.S7082

namespace Direct300.S7083

def slice : Slice := ⟨24570630547, 24573942951, 82461267974, 82472911924, 11643950⟩

theorem bounds : slice.Valid ∧ slice.pages = 207026 := by decide +kernel

def plan : Schedule 24570630547 24573942951 82461267974 82472911924 :=
  .leaf slice bounds.1

end Direct300.S7083

namespace Direct300.S7084

def slice : Slice := ⟨24573942951, 24577255335, 82472911924, 82484555875, 11643951⟩

theorem bounds : slice.Valid ∧ slice.pages = 207024 := by decide +kernel

def plan : Schedule 24573942951 24577255335 82472911924 82484555875 :=
  .leaf slice bounds.1

end Direct300.S7084

namespace Direct300.S7085

def slice : Slice := ⟨24577255335, 24580567698, 82484555875, 82496199822, 11643947⟩

theorem bounds : slice.Valid ∧ slice.pages = 207023 := by decide +kernel

def plan : Schedule 24577255335 24580567698 82484555875 82496199822 :=
  .leaf slice bounds.1

end Direct300.S7085

namespace Direct300.S7086

def slice : Slice := ⟨24580567698, 24583880042, 82496199822, 82507843774, 11643952⟩

theorem bounds : slice.Valid ∧ slice.pages = 207022 := by decide +kernel

def plan : Schedule 24580567698 24583880042 82496199822 82507843774 :=
  .leaf slice bounds.1

end Direct300.S7086

namespace Direct300.S7087

def slice : Slice := ⟨24583880042, 24587192365, 82507843774, 82519487723, 11643949⟩

theorem bounds : slice.Valid ∧ slice.pages = 207021 := by decide +kernel

def plan : Schedule 24583880042 24587192365 82507843774 82519487723 :=
  .leaf slice bounds.1

end Direct300.S7087

namespace Direct300.S7088

def slice : Slice := ⟨24587192365, 24590504668, 82519487723, 82531131673, 11643950⟩

theorem bounds : slice.Valid ∧ slice.pages = 207019 := by decide +kernel

def plan : Schedule 24587192365 24590504668 82519487723 82531131673 :=
  .leaf slice bounds.1

end Direct300.S7088

namespace Direct300.S7089

def slice : Slice := ⟨24590504668, 24593816950, 82531131673, 82542775620, 11643947⟩

theorem bounds : slice.Valid ∧ slice.pages = 207018 := by decide +kernel

def plan : Schedule 24590504668 24593816950 82531131673 82542775620 :=
  .leaf slice bounds.1

end Direct300.S7089

namespace Direct300.S7090

def slice : Slice := ⟨24593816950, 24597129213, 82542775620, 82554419572, 11643952⟩

theorem bounds : slice.Valid ∧ slice.pages = 207017 := by decide +kernel

def plan : Schedule 24593816950 24597129213 82542775620 82554419572 :=
  .leaf slice bounds.1

end Direct300.S7090

namespace Direct300.S7091

def slice : Slice := ⟨24597129213, 24600441455, 82554419572, 82566063520, 11643948⟩

theorem bounds : slice.Valid ∧ slice.pages = 207016 := by decide +kernel

def plan : Schedule 24597129213 24600441455 82554419572 82566063520 :=
  .leaf slice bounds.1

end Direct300.S7091

namespace Direct300.S7092

def slice : Slice := ⟨24600441455, 24603753677, 82566063520, 82577707469, 11643949⟩

theorem bounds : slice.Valid ∧ slice.pages = 207014 := by decide +kernel

def plan : Schedule 24600441455 24603753677 82566063520 82577707469 :=
  .leaf slice bounds.1

end Direct300.S7092

namespace Direct300.S7093

def slice : Slice := ⟨24603753677, 24607065879, 82577707469, 82589351418, 11643949⟩

theorem bounds : slice.Valid ∧ slice.pages = 207013 := by decide +kernel

def plan : Schedule 24603753677 24607065879 82577707469 82589351418 :=
  .leaf slice bounds.1

end Direct300.S7093

namespace Direct300.S7094

def slice : Slice := ⟨24607065879, 24610378061, 82589351418, 82600995369, 11643951⟩

theorem bounds : slice.Valid ∧ slice.pages = 207012 := by decide +kernel

def plan : Schedule 24607065879 24610378061 82589351418 82600995369 :=
  .leaf slice bounds.1

end Direct300.S7094

namespace Direct300.S7095

def slice : Slice := ⟨24610378061, 24613690222, 82600995369, 82612639317, 11643948⟩

theorem bounds : slice.Valid ∧ slice.pages = 207011 := by decide +kernel

def plan : Schedule 24610378061 24613690222 82600995369 82612639317 :=
  .leaf slice bounds.1

end Direct300.S7095

namespace Direct300.S7096

def slice : Slice := ⟨24613690222, 24617002364, 82612639317, 82624283268, 11643951⟩

theorem bounds : slice.Valid ∧ slice.pages = 207009 := by decide +kernel

def plan : Schedule 24613690222 24617002364 82612639317 82624283268 :=
  .leaf slice bounds.1

end Direct300.S7096

namespace Direct300.S7097

def slice : Slice := ⟨24617002364, 24620314485, 82624283268, 82635927217, 11643949⟩

theorem bounds : slice.Valid ∧ slice.pages = 207008 := by decide +kernel

def plan : Schedule 24617002364 24620314485 82624283268 82635927217 :=
  .leaf slice bounds.1

end Direct300.S7097

namespace Direct300.S7098

def slice : Slice := ⟨24620314485, 24623626586, 82635927217, 82647571166, 11643949⟩

theorem bounds : slice.Valid ∧ slice.pages = 207007 := by decide +kernel

def plan : Schedule 24620314485 24623626586 82635927217 82647571166 :=
  .leaf slice bounds.1

end Direct300.S7098

namespace Direct300.S7099

def slice : Slice := ⟨24623626586, 24626938667, 82647571166, 82659215116, 11643950⟩

theorem bounds : slice.Valid ∧ slice.pages = 207006 := by decide +kernel

def plan : Schedule 24623626586 24626938667 82647571166 82659215116 :=
  .leaf slice bounds.1

end Direct300.S7099

namespace Direct300.S7100

def slice : Slice := ⟨24626938667, 24630250727, 82659215116, 82670859063, 11643947⟩

theorem bounds : slice.Valid ∧ slice.pages = 207004 := by decide +kernel

def plan : Schedule 24626938667 24630250727 82659215116 82670859063 :=
  .leaf slice bounds.1

end Direct300.S7100

namespace Direct300.G71

def b19 : Schedule 24298944338 24630250727 81506464123 82670859063 :=
  (.join
    (.join
      (.join
        (.join
          (.join
            (.join
              S7001.plan
              (.join S7002.plan S7003.plan))
            (.join
              S7004.plan
              (.join S7005.plan S7006.plan)))
          (.join
            (.join
              S7007.plan
              (.join S7008.plan S7009.plan))
            (.join
              S7010.plan
              (.join S7011.plan S7012.plan))))
        (.join
          (.join
            (.join
              S7013.plan
              (.join S7014.plan S7015.plan))
            (.join
              S7016.plan
              (.join S7017.plan S7018.plan)))
          (.join
            (.join
              S7019.plan
              (.join S7020.plan S7021.plan))
            (.join
              (.join S7022.plan S7023.plan)
              (.join S7024.plan S7025.plan)))))
      (.join
        (.join
          (.join
            (.join
              S7026.plan
              (.join S7027.plan S7028.plan))
            (.join
              S7029.plan
              (.join S7030.plan S7031.plan)))
          (.join
            (.join
              S7032.plan
              (.join S7033.plan S7034.plan))
            (.join
              S7035.plan
              (.join S7036.plan S7037.plan))))
        (.join
          (.join
            (.join
              S7038.plan
              (.join S7039.plan S7040.plan))
            (.join
              S7041.plan
              (.join S7042.plan S7043.plan)))
          (.join
            (.join
              S7044.plan
              (.join S7045.plan S7046.plan))
            (.join
              (.join S7047.plan S7048.plan)
              (.join S7049.plan S7050.plan))))))
    (.join
      (.join
        (.join
          (.join
            (.join
              S7051.plan
              (.join S7052.plan S7053.plan))
            (.join
              S7054.plan
              (.join S7055.plan S7056.plan)))
          (.join
            (.join
              S7057.plan
              (.join S7058.plan S7059.plan))
            (.join
              S7060.plan
              (.join S7061.plan S7062.plan))))
        (.join
          (.join
            (.join
              S7063.plan
              (.join S7064.plan S7065.plan))
            (.join
              S7066.plan
              (.join S7067.plan S7068.plan)))
          (.join
            (.join
              S7069.plan
              (.join S7070.plan S7071.plan))
            (.join
              (.join S7072.plan S7073.plan)
              (.join S7074.plan S7075.plan)))))
      (.join
        (.join
          (.join
            (.join
              S7076.plan
              (.join S7077.plan S7078.plan))
            (.join
              S7079.plan
              (.join S7080.plan S7081.plan)))
          (.join
            (.join
              S7082.plan
              (.join S7083.plan S7084.plan))
            (.join
              S7085.plan
              (.join S7086.plan S7087.plan))))
        (.join
          (.join
            (.join
              S7088.plan
              (.join S7089.plan S7090.plan))
            (.join
              S7091.plan
              (.join S7092.plan S7093.plan)))
          (.join
            (.join
              S7094.plan
              (.join S7095.plan S7096.plan))
            (.join
              (.join S7097.plan S7098.plan)
              (.join S7099.plan S7100.plan)))))))

end Direct300.G71
