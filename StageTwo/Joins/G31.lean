import Direct300.Schedule

namespace Direct300.S3001

def slice : Slice := ⟨10828469000, 10831909318, 34929214270, 34940859278, 11645008⟩

theorem bounds : slice.Valid ∧ slice.pages = 215020 := by decide +kernel

def plan : Schedule 10828469000 10831909318 34929214270 34940859278 :=
  .leaf slice bounds.1

end Direct300.S3001

namespace Direct300.S3002

def slice : Slice := ⟨10831909318, 10835349585, 34940859278, 34952504287, 11645009⟩

theorem bounds : slice.Valid ∧ slice.pages = 215017 := by decide +kernel

def plan : Schedule 10831909318 10835349585 34940859278 34952504287 :=
  .leaf slice bounds.1

end Direct300.S3002

namespace Direct300.S3003

def slice : Slice := ⟨10835349585, 10838789801, 34952504287, 34964149298, 11645011⟩

theorem bounds : slice.Valid ∧ slice.pages = 215014 := by decide +kernel

def plan : Schedule 10835349585 10838789801 34952504287 34964149298 :=
  .leaf slice bounds.1

end Direct300.S3003

namespace Direct300.S3004

def slice : Slice := ⟨10838789801, 10842229966, 34964149298, 34975794309, 11645011⟩

theorem bounds : slice.Valid ∧ slice.pages = 215011 := by decide +kernel

def plan : Schedule 10838789801 10842229966 34964149298 34975794309 :=
  .leaf slice bounds.1

end Direct300.S3004

namespace Direct300.S3005

def slice : Slice := ⟨10842229966, 10845670079, 34975794309, 34987439319, 11645010⟩

theorem bounds : slice.Valid ∧ slice.pages = 215008 := by decide +kernel

def plan : Schedule 10842229966 10845670079 34975794309 34987439319 :=
  .leaf slice bounds.1

end Direct300.S3005

namespace Direct300.S3006

def slice : Slice := ⟨10845670079, 10849110140, 34987439319, 34999084325, 11645006⟩

theorem bounds : slice.Valid ∧ slice.pages = 215004 := by decide +kernel

def plan : Schedule 10845670079 10849110140 34987439319 34999084325 :=
  .leaf slice bounds.1

end Direct300.S3006

namespace Direct300.S3007

def slice : Slice := ⟨10849110140, 10852550151, 34999084325, 35010729336, 11645011⟩

theorem bounds : slice.Valid ∧ slice.pages = 215001 := by decide +kernel

def plan : Schedule 10849110140 10852550151 34999084325 35010729336 :=
  .leaf slice bounds.1

end Direct300.S3007

namespace Direct300.S3008

def slice : Slice := ⟨10852550151, 10855990110, 35010729336, 35022374346, 11645010⟩

theorem bounds : slice.Valid ∧ slice.pages = 214998 := by decide +kernel

def plan : Schedule 10852550151 10855990110 35010729336 35022374346 :=
  .leaf slice bounds.1

end Direct300.S3008

namespace Direct300.S3009

def slice : Slice := ⟨10855990110, 10859430018, 35022374346, 35034019354, 11645008⟩

theorem bounds : slice.Valid ∧ slice.pages = 214995 := by decide +kernel

def plan : Schedule 10855990110 10859430018 35022374346 35034019354 :=
  .leaf slice bounds.1

end Direct300.S3009

namespace Direct300.S3010

def slice : Slice := ⟨10859430018, 10862869875, 35034019354, 35045664364, 11645010⟩

theorem bounds : slice.Valid ∧ slice.pages = 214992 := by decide +kernel

def plan : Schedule 10859430018 10862869875 35034019354 35045664364 :=
  .leaf slice bounds.1

end Direct300.S3010

namespace Direct300.S3011

def slice : Slice := ⟨10862869875, 10866309681, 35045664364, 35057309375, 11645011⟩

theorem bounds : slice.Valid ∧ slice.pages = 214988 := by decide +kernel

def plan : Schedule 10862869875 10866309681 35045664364 35057309375 :=
  .leaf slice bounds.1

end Direct300.S3011

namespace Direct300.S3012

def slice : Slice := ⟨10866309681, 10869749435, 35057309375, 35068954383, 11645008⟩

theorem bounds : slice.Valid ∧ slice.pages = 214985 := by decide +kernel

def plan : Schedule 10866309681 10869749435 35057309375 35068954383 :=
  .leaf slice bounds.1

end Direct300.S3012

namespace Direct300.S3013

def slice : Slice := ⟨10869749435, 10873189138, 35068954383, 35080599392, 11645009⟩

theorem bounds : slice.Valid ∧ slice.pages = 214982 := by decide +kernel

def plan : Schedule 10869749435 10873189138 35068954383 35080599392 :=
  .leaf slice bounds.1

end Direct300.S3013

namespace Direct300.S3014

def slice : Slice := ⟨10873189138, 10876628790, 35080599392, 35092244401, 11645009⟩

theorem bounds : slice.Valid ∧ slice.pages = 214979 := by decide +kernel

def plan : Schedule 10873189138 10876628790 35080599392 35092244401 :=
  .leaf slice bounds.1

end Direct300.S3014

namespace Direct300.S3015

def slice : Slice := ⟨10876628790, 10880068391, 35092244401, 35103889411, 11645010⟩

theorem bounds : slice.Valid ∧ slice.pages = 214976 := by decide +kernel

def plan : Schedule 10876628790 10880068391 35092244401 35103889411 :=
  .leaf slice bounds.1

end Direct300.S3015

namespace Direct300.S3016

def slice : Slice := ⟨10880068391, 10883507941, 35103889411, 35115534420, 11645009⟩

theorem bounds : slice.Valid ∧ slice.pages = 214972 := by decide +kernel

def plan : Schedule 10880068391 10883507941 35103889411 35115534420 :=
  .leaf slice bounds.1

end Direct300.S3016

namespace Direct300.S3017

def slice : Slice := ⟨10883507941, 10886947440, 35115534420, 35127179432, 11645012⟩

theorem bounds : slice.Valid ∧ slice.pages = 214969 := by decide +kernel

def plan : Schedule 10883507941 10886947440 35115534420 35127179432 :=
  .leaf slice bounds.1

end Direct300.S3017

namespace Direct300.S3018

def slice : Slice := ⟨10886947440, 10890386887, 35127179432, 35138824438, 11645006⟩

theorem bounds : slice.Valid ∧ slice.pages = 214966 := by decide +kernel

def plan : Schedule 10886947440 10890386887 35127179432 35138824438 :=
  .leaf slice bounds.1

end Direct300.S3018

namespace Direct300.S3019

def slice : Slice := ⟨10890386887, 10893826284, 35138824438, 35150469450, 11645012⟩

theorem bounds : slice.Valid ∧ slice.pages = 214963 := by decide +kernel

def plan : Schedule 10890386887 10893826284 35138824438 35150469450 :=
  .leaf slice bounds.1

end Direct300.S3019

namespace Direct300.S3020

def slice : Slice := ⟨10893826284, 10897265629, 35150469450, 35162114457, 11645007⟩

theorem bounds : slice.Valid ∧ slice.pages = 214960 := by decide +kernel

def plan : Schedule 10893826284 10897265629 35150469450 35162114457 :=
  .leaf slice bounds.1

end Direct300.S3020

namespace Direct300.S3021

def slice : Slice := ⟨10897265629, 10900704924, 35162114457, 35173759468, 11645011⟩

theorem bounds : slice.Valid ∧ slice.pages = 214956 := by decide +kernel

def plan : Schedule 10897265629 10900704924 35162114457 35173759468 :=
  .leaf slice bounds.1

end Direct300.S3021

namespace Direct300.S3022

def slice : Slice := ⟨10900704924, 10904144167, 35173759468, 35185404475, 11645007⟩

theorem bounds : slice.Valid ∧ slice.pages = 214953 := by decide +kernel

def plan : Schedule 10900704924 10904144167 35173759468 35185404475 :=
  .leaf slice bounds.1

end Direct300.S3022

namespace Direct300.S3023

def slice : Slice := ⟨10904144167, 10907583360, 35185404475, 35197049487, 11645012⟩

theorem bounds : slice.Valid ∧ slice.pages = 214950 := by decide +kernel

def plan : Schedule 10904144167 10907583360 35185404475 35197049487 :=
  .leaf slice bounds.1

end Direct300.S3023

namespace Direct300.S3024

def slice : Slice := ⟨10907583360, 10911022501, 35197049487, 35208694495, 11645008⟩

theorem bounds : slice.Valid ∧ slice.pages = 214947 := by decide +kernel

def plan : Schedule 10907583360 10911022501 35197049487 35208694495 :=
  .leaf slice bounds.1

end Direct300.S3024

namespace Direct300.S3025

def slice : Slice := ⟨10911022501, 10914461592, 35208694495, 35220339507, 11645012⟩

theorem bounds : slice.Valid ∧ slice.pages = 214944 := by decide +kernel

def plan : Schedule 10911022501 10914461592 35208694495 35220339507 :=
  .leaf slice bounds.1

end Direct300.S3025

namespace Direct300.S3026

def slice : Slice := ⟨10914461592, 10917900632, 35220339507, 35231984516, 11645009⟩

theorem bounds : slice.Valid ∧ slice.pages = 214940 := by decide +kernel

def plan : Schedule 10914461592 10917900632 35220339507 35231984516 :=
  .leaf slice bounds.1

end Direct300.S3026

namespace Direct300.S3027

def slice : Slice := ⟨10917900632, 10921339620, 35231984516, 35243629524, 11645008⟩

theorem bounds : slice.Valid ∧ slice.pages = 214937 := by decide +kernel

def plan : Schedule 10917900632 10921339620 35231984516 35243629524 :=
  .leaf slice bounds.1

end Direct300.S3027

namespace Direct300.S3028

def slice : Slice := ⟨10921339620, 10924778558, 35243629524, 35255274534, 11645010⟩

theorem bounds : slice.Valid ∧ slice.pages = 214934 := by decide +kernel

def plan : Schedule 10921339620 10924778558 35243629524 35255274534 :=
  .leaf slice bounds.1

end Direct300.S3028

namespace Direct300.S3029

def slice : Slice := ⟨10924778558, 10928217445, 35255274534, 35266919543, 11645009⟩

theorem bounds : slice.Valid ∧ slice.pages = 214931 := by decide +kernel

def plan : Schedule 10924778558 10928217445 35255274534 35266919543 :=
  .leaf slice bounds.1

end Direct300.S3029

namespace Direct300.S3030

def slice : Slice := ⟨10928217445, 10931656281, 35266919543, 35278564551, 11645008⟩

theorem bounds : slice.Valid ∧ slice.pages = 214928 := by decide +kernel

def plan : Schedule 10928217445 10931656281 35266919543 35278564551 :=
  .leaf slice bounds.1

end Direct300.S3030

namespace Direct300.S3031

def slice : Slice := ⟨10931656281, 10935095066, 35278564551, 35290209560, 11645009⟩

theorem bounds : slice.Valid ∧ slice.pages = 214925 := by decide +kernel

def plan : Schedule 10931656281 10935095066 35278564551 35290209560 :=
  .leaf slice bounds.1

end Direct300.S3031

namespace Direct300.S3032

def slice : Slice := ⟨10935095066, 10938533801, 35290209560, 35301854572, 11645012⟩

theorem bounds : slice.Valid ∧ slice.pages = 214921 := by decide +kernel

def plan : Schedule 10935095066 10938533801 35290209560 35301854572 :=
  .leaf slice bounds.1

end Direct300.S3032

namespace Direct300.S3033

def slice : Slice := ⟨10938533801, 10941972485, 35301854572, 35313499582, 11645010⟩

theorem bounds : slice.Valid ∧ slice.pages = 214918 := by decide +kernel

def plan : Schedule 10938533801 10941972485 35301854572 35313499582 :=
  .leaf slice bounds.1

end Direct300.S3033

namespace Direct300.S3034

def slice : Slice := ⟨10941972485, 10945411117, 35313499582, 35325144590, 11645008⟩

theorem bounds : slice.Valid ∧ slice.pages = 214915 := by decide +kernel

def plan : Schedule 10941972485 10945411117 35313499582 35325144590 :=
  .leaf slice bounds.1

end Direct300.S3034

namespace Direct300.S3035

def slice : Slice := ⟨10945411117, 10948849699, 35325144590, 35336789598, 11645008⟩

theorem bounds : slice.Valid ∧ slice.pages = 214912 := by decide +kernel

def plan : Schedule 10945411117 10948849699 35325144590 35336789598 :=
  .leaf slice bounds.1

end Direct300.S3035

namespace Direct300.S3036

def slice : Slice := ⟨10948849699, 10952288231, 35336789598, 35348434610, 11645012⟩

theorem bounds : slice.Valid ∧ slice.pages = 214909 := by decide +kernel

def plan : Schedule 10948849699 10952288231 35336789598 35348434610 :=
  .leaf slice bounds.1

end Direct300.S3036

namespace Direct300.S3037

def slice : Slice := ⟨10952288231, 10955726711, 35348434610, 35360079618, 11645008⟩

theorem bounds : slice.Valid ∧ slice.pages = 214905 := by decide +kernel

def plan : Schedule 10952288231 10955726711 35348434610 35360079618 :=
  .leaf slice bounds.1

end Direct300.S3037

namespace Direct300.S3038

def slice : Slice := ⟨10955726711, 10959165141, 35360079618, 35371724627, 11645009⟩

theorem bounds : slice.Valid ∧ slice.pages = 214902 := by decide +kernel

def plan : Schedule 10955726711 10959165141 35360079618 35371724627 :=
  .leaf slice bounds.1

end Direct300.S3038

namespace Direct300.S3039

def slice : Slice := ⟨10959165141, 10962603520, 35371724627, 35383369636, 11645009⟩

theorem bounds : slice.Valid ∧ slice.pages = 214899 := by decide +kernel

def plan : Schedule 10959165141 10962603520 35371724627 35383369636 :=
  .leaf slice bounds.1

end Direct300.S3039

namespace Direct300.S3040

def slice : Slice := ⟨10962603520, 10966041849, 35383369636, 35395014648, 11645012⟩

theorem bounds : slice.Valid ∧ slice.pages = 214896 := by decide +kernel

def plan : Schedule 10962603520 10966041849 35383369636 35395014648 :=
  .leaf slice bounds.1

end Direct300.S3040

namespace Direct300.S3041

def slice : Slice := ⟨10966041849, 10969480127, 35395014648, 35406659657, 11645009⟩

theorem bounds : slice.Valid ∧ slice.pages = 214893 := by decide +kernel

def plan : Schedule 10966041849 10969480127 35395014648 35406659657 :=
  .leaf slice bounds.1

end Direct300.S3041

namespace Direct300.S3042

def slice : Slice := ⟨10969480127, 10972918354, 35406659657, 35418304666, 11645009⟩

theorem bounds : slice.Valid ∧ slice.pages = 214890 := by decide +kernel

def plan : Schedule 10969480127 10972918354 35406659657 35418304666 :=
  .leaf slice bounds.1

end Direct300.S3042

namespace Direct300.S3043

def slice : Slice := ⟨10972918354, 10976356531, 35418304666, 35429949676, 11645010⟩

theorem bounds : slice.Valid ∧ slice.pages = 214887 := by decide +kernel

def plan : Schedule 10972918354 10976356531 35418304666 35429949676 :=
  .leaf slice bounds.1

end Direct300.S3043

namespace Direct300.S3044

def slice : Slice := ⟨10976356531, 10979794656, 35429949676, 35441594683, 11645007⟩

theorem bounds : slice.Valid ∧ slice.pages = 214883 := by decide +kernel

def plan : Schedule 10976356531 10979794656 35429949676 35441594683 :=
  .leaf slice bounds.1

end Direct300.S3044

namespace Direct300.S3045

def slice : Slice := ⟨10979794656, 10983232732, 35441594683, 35453239695, 11645012⟩

theorem bounds : slice.Valid ∧ slice.pages = 214880 := by decide +kernel

def plan : Schedule 10979794656 10983232732 35441594683 35453239695 :=
  .leaf slice bounds.1

end Direct300.S3045

namespace Direct300.S3046

def slice : Slice := ⟨10983232732, 10986670757, 35453239695, 35464884705, 11645010⟩

theorem bounds : slice.Valid ∧ slice.pages = 214877 := by decide +kernel

def plan : Schedule 10983232732 10986670757 35453239695 35464884705 :=
  .leaf slice bounds.1

end Direct300.S3046

namespace Direct300.S3047

def slice : Slice := ⟨10986670757, 10990108731, 35464884705, 35476529713, 11645008⟩

theorem bounds : slice.Valid ∧ slice.pages = 214874 := by decide +kernel

def plan : Schedule 10986670757 10990108731 35464884705 35476529713 :=
  .leaf slice bounds.1

end Direct300.S3047

namespace Direct300.S3048

def slice : Slice := ⟨10990108731, 10993546655, 35476529713, 35488174723, 11645010⟩

theorem bounds : slice.Valid ∧ slice.pages = 214871 := by decide +kernel

def plan : Schedule 10990108731 10993546655 35476529713 35488174723 :=
  .leaf slice bounds.1

end Direct300.S3048

namespace Direct300.S3049

def slice : Slice := ⟨10993546655, 10996984528, 35488174723, 35499819732, 11645009⟩

theorem bounds : slice.Valid ∧ slice.pages = 214868 := by decide +kernel

def plan : Schedule 10993546655 10996984528 35488174723 35499819732 :=
  .leaf slice bounds.1

end Direct300.S3049

namespace Direct300.S3050

def slice : Slice := ⟨10996984528, 11000422351, 35499819732, 35511464742, 11645010⟩

theorem bounds : slice.Valid ∧ slice.pages = 214864 := by decide +kernel

def plan : Schedule 10996984528 11000422351 35499819732 35511464742 :=
  .leaf slice bounds.1

end Direct300.S3050

namespace Direct300.S3051

def slice : Slice := ⟨11000422351, 11003860123, 35511464742, 35523109751, 11645009⟩

theorem bounds : slice.Valid ∧ slice.pages = 214861 := by decide +kernel

def plan : Schedule 11000422351 11003860123 35511464742 35523109751 :=
  .leaf slice bounds.1

end Direct300.S3051

namespace Direct300.S3052

def slice : Slice := ⟨11003860123, 11007297845, 35523109751, 35534754761, 11645010⟩

theorem bounds : slice.Valid ∧ slice.pages = 214858 := by decide +kernel

def plan : Schedule 11003860123 11007297845 35523109751 35534754761 :=
  .leaf slice bounds.1

end Direct300.S3052

namespace Direct300.S3053

def slice : Slice := ⟨11007297845, 11010735516, 35534754761, 35546399770, 11645009⟩

theorem bounds : slice.Valid ∧ slice.pages = 214855 := by decide +kernel

def plan : Schedule 11007297845 11010735516 35534754761 35546399770 :=
  .leaf slice bounds.1

end Direct300.S3053

namespace Direct300.S3054

def slice : Slice := ⟨11010735516, 11014173137, 35546399770, 35558044779, 11645009⟩

theorem bounds : slice.Valid ∧ slice.pages = 214852 := by decide +kernel

def plan : Schedule 11010735516 11014173137 35546399770 35558044779 :=
  .leaf slice bounds.1

end Direct300.S3054

namespace Direct300.S3055

def slice : Slice := ⟨11014173137, 11017610707, 35558044779, 35569689787, 11645008⟩

theorem bounds : slice.Valid ∧ slice.pages = 214849 := by decide +kernel

def plan : Schedule 11014173137 11017610707 35558044779 35569689787 :=
  .leaf slice bounds.1

end Direct300.S3055

namespace Direct300.S3056

def slice : Slice := ⟨11017610707, 11021048227, 35569689787, 35581334796, 11645009⟩

theorem bounds : slice.Valid ∧ slice.pages = 214845 := by decide +kernel

def plan : Schedule 11017610707 11021048227 35569689787 35581334796 :=
  .leaf slice bounds.1

end Direct300.S3056

namespace Direct300.S3057

def slice : Slice := ⟨11021048227, 11024485697, 35581334796, 35592979806, 11645010⟩

theorem bounds : slice.Valid ∧ slice.pages = 214842 := by decide +kernel

def plan : Schedule 11021048227 11024485697 35581334796 35592979806 :=
  .leaf slice bounds.1

end Direct300.S3057

namespace Direct300.S3058

def slice : Slice := ⟨11024485697, 11027923117, 35592979806, 35604624818, 11645012⟩

theorem bounds : slice.Valid ∧ slice.pages = 214839 := by decide +kernel

def plan : Schedule 11024485697 11027923117 35592979806 35604624818 :=
  .leaf slice bounds.1

end Direct300.S3058

namespace Direct300.S3059

def slice : Slice := ⟨11027923117, 11031360486, 35604624818, 35616269828, 11645010⟩

theorem bounds : slice.Valid ∧ slice.pages = 214836 := by decide +kernel

def plan : Schedule 11027923117 11031360486 35604624818 35616269828 :=
  .leaf slice bounds.1

end Direct300.S3059

namespace Direct300.S3060

def slice : Slice := ⟨11031360486, 11034797804, 35616269828, 35627914834, 11645006⟩

theorem bounds : slice.Valid ∧ slice.pages = 214833 := by decide +kernel

def plan : Schedule 11031360486 11034797804 35616269828 35627914834 :=
  .leaf slice bounds.1

end Direct300.S3060

namespace Direct300.S3061

def slice : Slice := ⟨11034797804, 11038235073, 35627914834, 35639559846, 11645012⟩

theorem bounds : slice.Valid ∧ slice.pages = 214830 := by decide +kernel

def plan : Schedule 11034797804 11038235073 35627914834 35639559846 :=
  .leaf slice bounds.1

end Direct300.S3061

namespace Direct300.S3062

def slice : Slice := ⟨11038235073, 11041672291, 35639559846, 35651204854, 11645008⟩

theorem bounds : slice.Valid ∧ slice.pages = 214827 := by decide +kernel

def plan : Schedule 11038235073 11041672291 35639559846 35651204854 :=
  .leaf slice bounds.1

end Direct300.S3062

namespace Direct300.S3063

def slice : Slice := ⟨11041672291, 11045109459, 35651204854, 35662849864, 11645010⟩

theorem bounds : slice.Valid ∧ slice.pages = 214823 := by decide +kernel

def plan : Schedule 11041672291 11045109459 35651204854 35662849864 :=
  .leaf slice bounds.1

end Direct300.S3063

namespace Direct300.S3064

def slice : Slice := ⟨11045109459, 11048546577, 35662849864, 35674494875, 11645011⟩

theorem bounds : slice.Valid ∧ slice.pages = 214820 := by decide +kernel

def plan : Schedule 11045109459 11048546577 35662849864 35674494875 :=
  .leaf slice bounds.1

end Direct300.S3064

namespace Direct300.S3065

def slice : Slice := ⟨11048546577, 11051983644, 35674494875, 35686139882, 11645007⟩

theorem bounds : slice.Valid ∧ slice.pages = 214817 := by decide +kernel

def plan : Schedule 11048546577 11051983644 35674494875 35686139882 :=
  .leaf slice bounds.1

end Direct300.S3065

namespace Direct300.S3066

def slice : Slice := ⟨11051983644, 11055420661, 35686139882, 35697784891, 11645009⟩

theorem bounds : slice.Valid ∧ slice.pages = 214814 := by decide +kernel

def plan : Schedule 11051983644 11055420661 35686139882 35697784891 :=
  .leaf slice bounds.1

end Direct300.S3066

namespace Direct300.S3067

def slice : Slice := ⟨11055420661, 11058857628, 35697784891, 35709429901, 11645010⟩

theorem bounds : slice.Valid ∧ slice.pages = 214811 := by decide +kernel

def plan : Schedule 11055420661 11058857628 35697784891 35709429901 :=
  .leaf slice bounds.1

end Direct300.S3067

namespace Direct300.S3068

def slice : Slice := ⟨11058857628, 11062294545, 35709429901, 35721074911, 11645010⟩

theorem bounds : slice.Valid ∧ slice.pages = 214808 := by decide +kernel

def plan : Schedule 11058857628 11062294545 35709429901 35721074911 :=
  .leaf slice bounds.1

end Direct300.S3068

namespace Direct300.S3069

def slice : Slice := ⟨11062294545, 11065731412, 35721074911, 35732719922, 11645011⟩

theorem bounds : slice.Valid ∧ slice.pages = 214805 := by decide +kernel

def plan : Schedule 11062294545 11065731412 35721074911 35732719922 :=
  .leaf slice bounds.1

end Direct300.S3069

namespace Direct300.S3070

def slice : Slice := ⟨11065731412, 11069168228, 35732719922, 35744364930, 11645008⟩

theorem bounds : slice.Valid ∧ slice.pages = 214801 := by decide +kernel

def plan : Schedule 11065731412 11069168228 35732719922 35744364930 :=
  .leaf slice bounds.1

end Direct300.S3070

namespace Direct300.S3071

def slice : Slice := ⟨11069168228, 11072604995, 35744364930, 35756009940, 11645010⟩

theorem bounds : slice.Valid ∧ slice.pages = 214798 := by decide +kernel

def plan : Schedule 11069168228 11072604995 35744364930 35756009940 :=
  .leaf slice bounds.1

end Direct300.S3071

namespace Direct300.S3072

def slice : Slice := ⟨11072604995, 11076041711, 35756009940, 35767654948, 11645008⟩

theorem bounds : slice.Valid ∧ slice.pages = 214795 := by decide +kernel

def plan : Schedule 11072604995 11076041711 35756009940 35767654948 :=
  .leaf slice bounds.1

end Direct300.S3072

namespace Direct300.S3073

def slice : Slice := ⟨11076041711, 11079478377, 35767654948, 35779299958, 11645010⟩

theorem bounds : slice.Valid ∧ slice.pages = 214792 := by decide +kernel

def plan : Schedule 11076041711 11079478377 35767654948 35779299958 :=
  .leaf slice bounds.1

end Direct300.S3073

namespace Direct300.S3074

def slice : Slice := ⟨11079478377, 11082914993, 35779299958, 35790944966, 11645008⟩

theorem bounds : slice.Valid ∧ slice.pages = 214789 := by decide +kernel

def plan : Schedule 11079478377 11082914993 35779299958 35790944966 :=
  .leaf slice bounds.1

end Direct300.S3074

namespace Direct300.S3075

def slice : Slice := ⟨11082914993, 11086351559, 35790944966, 35802589976, 11645010⟩

theorem bounds : slice.Valid ∧ slice.pages = 214786 := by decide +kernel

def plan : Schedule 11082914993 11086351559 35790944966 35802589976 :=
  .leaf slice bounds.1

end Direct300.S3075

namespace Direct300.S3076

def slice : Slice := ⟨11086351559, 11089788076, 35802589976, 35814234988, 11645012⟩

theorem bounds : slice.Valid ∧ slice.pages = 214783 := by decide +kernel

def plan : Schedule 11086351559 11089788076 35802589976 35814234988 :=
  .leaf slice bounds.1

end Direct300.S3076

namespace Direct300.S3077

def slice : Slice := ⟨11089788076, 11093224542, 35814234988, 35825879997, 11645009⟩

theorem bounds : slice.Valid ∧ slice.pages = 214780 := by decide +kernel

def plan : Schedule 11089788076 11093224542 35814234988 35825879997 :=
  .leaf slice bounds.1

end Direct300.S3077

namespace Direct300.S3078

def slice : Slice := ⟨11093224542, 11096660958, 35825879997, 35837525006, 11645009⟩

theorem bounds : slice.Valid ∧ slice.pages = 214776 := by decide +kernel

def plan : Schedule 11093224542 11096660958 35825879997 35837525006 :=
  .leaf slice bounds.1

end Direct300.S3078

namespace Direct300.S3079

def slice : Slice := ⟨11096660958, 11100097324, 35837525006, 35849170016, 11645010⟩

theorem bounds : slice.Valid ∧ slice.pages = 214773 := by decide +kernel

def plan : Schedule 11096660958 11100097324 35837525006 35849170016 :=
  .leaf slice bounds.1

end Direct300.S3079

namespace Direct300.S3080

def slice : Slice := ⟨11100097324, 11103533640, 35849170016, 35860815024, 11645008⟩

theorem bounds : slice.Valid ∧ slice.pages = 214770 := by decide +kernel

def plan : Schedule 11100097324 11103533640 35849170016 35860815024 :=
  .leaf slice bounds.1

end Direct300.S3080

namespace Direct300.S3081

def slice : Slice := ⟨11103533640, 11106969906, 35860815024, 35872460033, 11645009⟩

theorem bounds : slice.Valid ∧ slice.pages = 214767 := by decide +kernel

def plan : Schedule 11103533640 11106969906 35860815024 35872460033 :=
  .leaf slice bounds.1

end Direct300.S3081

namespace Direct300.S3082

def slice : Slice := ⟨11106969906, 11110406122, 35872460033, 35884105042, 11645009⟩

theorem bounds : slice.Valid ∧ slice.pages = 214764 := by decide +kernel

def plan : Schedule 11106969906 11110406122 35872460033 35884105042 :=
  .leaf slice bounds.1

end Direct300.S3082

namespace Direct300.S3083

def slice : Slice := ⟨11110406122, 11113842289, 35884105042, 35895750053, 11645011⟩

theorem bounds : slice.Valid ∧ slice.pages = 214761 := by decide +kernel

def plan : Schedule 11110406122 11113842289 35884105042 35895750053 :=
  .leaf slice bounds.1

end Direct300.S3083

namespace Direct300.S3084

def slice : Slice := ⟨11113842289, 11117278405, 35895750053, 35907395061, 11645008⟩

theorem bounds : slice.Valid ∧ slice.pages = 214758 := by decide +kernel

def plan : Schedule 11113842289 11117278405 35895750053 35907395061 :=
  .leaf slice bounds.1

end Direct300.S3084

namespace Direct300.S3085

def slice : Slice := ⟨11117278405, 11120714472, 35907395061, 35919040073, 11645012⟩

theorem bounds : slice.Valid ∧ slice.pages = 214755 := by decide +kernel

def plan : Schedule 11117278405 11120714472 35907395061 35919040073 :=
  .leaf slice bounds.1

end Direct300.S3085

namespace Direct300.S3086

def slice : Slice := ⟨11120714472, 11124150488, 35919040073, 35930685079, 11645006⟩

theorem bounds : slice.Valid ∧ slice.pages = 214751 := by decide +kernel

def plan : Schedule 11120714472 11124150488 35919040073 35930685079 :=
  .leaf slice bounds.1

end Direct300.S3086

namespace Direct300.S3087

def slice : Slice := ⟨11124150488, 11127586455, 35930685079, 35942330090, 11645011⟩

theorem bounds : slice.Valid ∧ slice.pages = 214748 := by decide +kernel

def plan : Schedule 11124150488 11127586455 35930685079 35942330090 :=
  .leaf slice bounds.1

end Direct300.S3087

namespace Direct300.S3088

def slice : Slice := ⟨11127586455, 11131022372, 35942330090, 35953975098, 11645008⟩

theorem bounds : slice.Valid ∧ slice.pages = 214745 := by decide +kernel

def plan : Schedule 11127586455 11131022372 35942330090 35953975098 :=
  .leaf slice bounds.1

end Direct300.S3088

namespace Direct300.S3089

def slice : Slice := ⟨11131022372, 11134458240, 35953975098, 35965620110, 11645012⟩

theorem bounds : slice.Valid ∧ slice.pages = 214742 := by decide +kernel

def plan : Schedule 11131022372 11134458240 35953975098 35965620110 :=
  .leaf slice bounds.1

end Direct300.S3089

namespace Direct300.S3090

def slice : Slice := ⟨11134458240, 11137894057, 35965620110, 35977265118, 11645008⟩

theorem bounds : slice.Valid ∧ slice.pages = 214739 := by decide +kernel

def plan : Schedule 11134458240 11137894057 35965620110 35977265118 :=
  .leaf slice bounds.1

end Direct300.S3090

namespace Direct300.S3091

def slice : Slice := ⟨11137894057, 11141329825, 35977265118, 35988910128, 11645010⟩

theorem bounds : slice.Valid ∧ slice.pages = 214736 := by decide +kernel

def plan : Schedule 11137894057 11141329825 35977265118 35988910128 :=
  .leaf slice bounds.1

end Direct300.S3091

namespace Direct300.S3092

def slice : Slice := ⟨11141329825, 11144765543, 35988910128, 36000555138, 11645010⟩

theorem bounds : slice.Valid ∧ slice.pages = 214733 := by decide +kernel

def plan : Schedule 11141329825 11144765543 35988910128 36000555138 :=
  .leaf slice bounds.1

end Direct300.S3092

namespace Direct300.S3093

def slice : Slice := ⟨11144765543, 11148201211, 36000555138, 36012200146, 11645008⟩

theorem bounds : slice.Valid ∧ slice.pages = 214730 := by decide +kernel

def plan : Schedule 11144765543 11148201211 36000555138 36012200146 :=
  .leaf slice bounds.1

end Direct300.S3093

namespace Direct300.S3094

def slice : Slice := ⟨11148201211, 11151636829, 36012200146, 36023845155, 11645009⟩

theorem bounds : slice.Valid ∧ slice.pages = 214727 := by decide +kernel

def plan : Schedule 11148201211 11151636829 36012200146 36023845155 :=
  .leaf slice bounds.1

end Direct300.S3094

namespace Direct300.S3095

def slice : Slice := ⟨11151636829, 11155072398, 36023845155, 36035490165, 11645010⟩

theorem bounds : slice.Valid ∧ slice.pages = 214724 := by decide +kernel

def plan : Schedule 11151636829 11155072398 36023845155 36035490165 :=
  .leaf slice bounds.1

end Direct300.S3095

namespace Direct300.S3096

def slice : Slice := ⟨11155072398, 11158507917, 36035490165, 36047135174, 11645009⟩

theorem bounds : slice.Valid ∧ slice.pages = 214720 := by decide +kernel

def plan : Schedule 11155072398 11158507917 36035490165 36047135174 :=
  .leaf slice bounds.1

end Direct300.S3096

namespace Direct300.S3097

def slice : Slice := ⟨11158507917, 11161943387, 36047135174, 36058780185, 11645011⟩

theorem bounds : slice.Valid ∧ slice.pages = 214717 := by decide +kernel

def plan : Schedule 11158507917 11161943387 36047135174 36058780185 :=
  .leaf slice bounds.1

end Direct300.S3097

namespace Direct300.S3098

def slice : Slice := ⟨11161943387, 11165378807, 36058780185, 36070425194, 11645009⟩

theorem bounds : slice.Valid ∧ slice.pages = 214714 := by decide +kernel

def plan : Schedule 11161943387 11165378807 36058780185 36070425194 :=
  .leaf slice bounds.1

end Direct300.S3098

namespace Direct300.S3099

def slice : Slice := ⟨11165378807, 11168814177, 36070425194, 36082070204, 11645010⟩

theorem bounds : slice.Valid ∧ slice.pages = 214711 := by decide +kernel

def plan : Schedule 11165378807 11168814177 36070425194 36082070204 :=
  .leaf slice bounds.1

end Direct300.S3099

namespace Direct300.S3100

def slice : Slice := ⟨11168814177, 11172249497, 36082070204, 36093715211, 11645007⟩

theorem bounds : slice.Valid ∧ slice.pages = 214708 := by decide +kernel

def plan : Schedule 11168814177 11172249497 36082070204 36093715211 :=
  .leaf slice bounds.1

end Direct300.S3100

namespace Direct300.G31

def b18 : Schedule 10828469000 11172249497 34929214270 36093715211 :=
  (.join
    (.join
      (.join
        (.join
          (.join
            (.join
              S3001.plan
              (.join S3002.plan S3003.plan))
            (.join
              S3004.plan
              (.join S3005.plan S3006.plan)))
          (.join
            (.join
              S3007.plan
              (.join S3008.plan S3009.plan))
            (.join
              S3010.plan
              (.join S3011.plan S3012.plan))))
        (.join
          (.join
            (.join
              S3013.plan
              (.join S3014.plan S3015.plan))
            (.join
              S3016.plan
              (.join S3017.plan S3018.plan)))
          (.join
            (.join
              S3019.plan
              (.join S3020.plan S3021.plan))
            (.join
              (.join S3022.plan S3023.plan)
              (.join S3024.plan S3025.plan)))))
      (.join
        (.join
          (.join
            (.join
              S3026.plan
              (.join S3027.plan S3028.plan))
            (.join
              S3029.plan
              (.join S3030.plan S3031.plan)))
          (.join
            (.join
              S3032.plan
              (.join S3033.plan S3034.plan))
            (.join
              S3035.plan
              (.join S3036.plan S3037.plan))))
        (.join
          (.join
            (.join
              S3038.plan
              (.join S3039.plan S3040.plan))
            (.join
              S3041.plan
              (.join S3042.plan S3043.plan)))
          (.join
            (.join
              S3044.plan
              (.join S3045.plan S3046.plan))
            (.join
              (.join S3047.plan S3048.plan)
              (.join S3049.plan S3050.plan))))))
    (.join
      (.join
        (.join
          (.join
            (.join
              S3051.plan
              (.join S3052.plan S3053.plan))
            (.join
              S3054.plan
              (.join S3055.plan S3056.plan)))
          (.join
            (.join
              S3057.plan
              (.join S3058.plan S3059.plan))
            (.join
              S3060.plan
              (.join S3061.plan S3062.plan))))
        (.join
          (.join
            (.join
              S3063.plan
              (.join S3064.plan S3065.plan))
            (.join
              S3066.plan
              (.join S3067.plan S3068.plan)))
          (.join
            (.join
              S3069.plan
              (.join S3070.plan S3071.plan))
            (.join
              (.join S3072.plan S3073.plan)
              (.join S3074.plan S3075.plan)))))
      (.join
        (.join
          (.join
            (.join
              S3076.plan
              (.join S3077.plan S3078.plan))
            (.join
              S3079.plan
              (.join S3080.plan S3081.plan)))
          (.join
            (.join
              S3082.plan
              (.join S3083.plan S3084.plan))
            (.join
              S3085.plan
              (.join S3086.plan S3087.plan))))
        (.join
          (.join
            (.join
              S3088.plan
              (.join S3089.plan S3090.plan))
            (.join
              S3091.plan
              (.join S3092.plan S3093.plan)))
          (.join
            (.join
              S3094.plan
              (.join S3095.plan S3096.plan))
            (.join
              (.join S3097.plan S3098.plan)
              (.join S3099.plan S3100.plan)))))))

end Direct300.G31
