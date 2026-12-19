import Direct300.Schedule

namespace Direct300.S3601

def slice : Slice := ⟨12884032724, 12887445159, 41916219927, 41927864937, 11645010⟩

theorem bounds : slice.Valid ∧ slice.pages = 213278 := by decide +kernel

def plan : Schedule 12884032724 12887445159 41916219927 41927864937 :=
  .leaf slice bounds.1

end Direct300.S3601

namespace Direct300.S3602

def slice : Slice := ⟨12887445159, 12890857551, 41927864937, 41939509945, 11645008⟩

theorem bounds : slice.Valid ∧ slice.pages = 213275 := by decide +kernel

def plan : Schedule 12887445159 12890857551 41927864937 41939509945 :=
  .leaf slice bounds.1

end Direct300.S3602

namespace Direct300.S3603

def slice : Slice := ⟨12890857551, 12894269902, 41939509945, 41951154956, 11645011⟩

theorem bounds : slice.Valid ∧ slice.pages = 213272 := by decide +kernel

def plan : Schedule 12890857551 12894269902 41939509945 41951154956 :=
  .leaf slice bounds.1

end Direct300.S3603

namespace Direct300.S3604

def slice : Slice := ⟨12894269902, 12897682210, 41951154956, 41962799965, 11645009⟩

theorem bounds : slice.Valid ∧ slice.pages = 213270 := by decide +kernel

def plan : Schedule 12894269902 12897682210 41951154956 41962799965 :=
  .leaf slice bounds.1

end Direct300.S3604

namespace Direct300.S3605

def slice : Slice := ⟨12897682210, 12901094476, 41962799965, 41974444974, 11645009⟩

theorem bounds : slice.Valid ∧ slice.pages = 213267 := by decide +kernel

def plan : Schedule 12897682210 12901094476 41962799965 41974444974 :=
  .leaf slice bounds.1

end Direct300.S3605

namespace Direct300.S3606

def slice : Slice := ⟨12901094476, 12904506700, 41974444974, 41986089983, 11645009⟩

theorem bounds : slice.Valid ∧ slice.pages = 213264 := by decide +kernel

def plan : Schedule 12901094476 12904506700 41974444974 41986089983 :=
  .leaf slice bounds.1

end Direct300.S3606

namespace Direct300.S3607

def slice : Slice := ⟨12904506700, 12907918882, 41986089983, 41997734992, 11645009⟩

theorem bounds : slice.Valid ∧ slice.pages = 213262 := by decide +kernel

def plan : Schedule 12904506700 12907918882 41986089983 41997734992 :=
  .leaf slice bounds.1

end Direct300.S3607

namespace Direct300.S3608

def slice : Slice := ⟨12907918882, 12911331022, 41997734992, 42009380001, 11645009⟩

theorem bounds : slice.Valid ∧ slice.pages = 213259 := by decide +kernel

def plan : Schedule 12907918882 12911331022 41997734992 42009380001 :=
  .leaf slice bounds.1

end Direct300.S3608

namespace Direct300.S3609

def slice : Slice := ⟨12911331022, 12914743120, 42009380001, 42021025012, 11645011⟩

theorem bounds : slice.Valid ∧ slice.pages = 213257 := by decide +kernel

def plan : Schedule 12911331022 12914743120 42009380001 42021025012 :=
  .leaf slice bounds.1

end Direct300.S3609

namespace Direct300.S3610

def slice : Slice := ⟨12914743120, 12918155176, 42021025012, 42032670022, 11645010⟩

theorem bounds : slice.Valid ∧ slice.pages = 213254 := by decide +kernel

def plan : Schedule 12914743120 12918155176 42021025012 42032670022 :=
  .leaf slice bounds.1

end Direct300.S3610

namespace Direct300.S3611

def slice : Slice := ⟨12918155176, 12921567190, 42032670022, 42044315032, 11645010⟩

theorem bounds : slice.Valid ∧ slice.pages = 213251 := by decide +kernel

def plan : Schedule 12918155176 12921567190 42032670022 42044315032 :=
  .leaf slice bounds.1

end Direct300.S3611

namespace Direct300.S3612

def slice : Slice := ⟨12921567190, 12924979162, 42044315032, 42055960041, 11645009⟩

theorem bounds : slice.Valid ∧ slice.pages = 213249 := by decide +kernel

def plan : Schedule 12921567190 12924979162 42044315032 42055960041 :=
  .leaf slice bounds.1

end Direct300.S3612

namespace Direct300.S3613

def slice : Slice := ⟨12924979162, 12928391091, 42055960041, 42067605048, 11645007⟩

theorem bounds : slice.Valid ∧ slice.pages = 213246 := by decide +kernel

def plan : Schedule 12924979162 12928391091 42055960041 42067605048 :=
  .leaf slice bounds.1

end Direct300.S3613

namespace Direct300.S3614

def slice : Slice := ⟨12928391091, 12931802979, 42067605048, 42079250059, 11645011⟩

theorem bounds : slice.Valid ∧ slice.pages = 213243 := by decide +kernel

def plan : Schedule 12928391091 12931802979 42067605048 42079250059 :=
  .leaf slice bounds.1

end Direct300.S3614

namespace Direct300.S3615

def slice : Slice := ⟨12931802979, 12935214825, 42079250059, 42090895067, 11645008⟩

theorem bounds : slice.Valid ∧ slice.pages = 213241 := by decide +kernel

def plan : Schedule 12931802979 12935214825 42079250059 42090895067 :=
  .leaf slice bounds.1

end Direct300.S3615

namespace Direct300.S3616

def slice : Slice := ⟨12935214825, 12938626629, 42090895067, 42102540078, 11645011⟩

theorem bounds : slice.Valid ∧ slice.pages = 213238 := by decide +kernel

def plan : Schedule 12935214825 12938626629 42090895067 42102540078 :=
  .leaf slice bounds.1

end Direct300.S3616

namespace Direct300.S3617

def slice : Slice := ⟨12938626629, 12942038391, 42102540078, 42114185088, 11645010⟩

theorem bounds : slice.Valid ∧ slice.pages = 213236 := by decide +kernel

def plan : Schedule 12938626629 12942038391 42102540078 42114185088 :=
  .leaf slice bounds.1

end Direct300.S3617

namespace Direct300.S3618

def slice : Slice := ⟨12942038391, 12945450111, 42114185088, 42125830096, 11645008⟩

theorem bounds : slice.Valid ∧ slice.pages = 213233 := by decide +kernel

def plan : Schedule 12942038391 12945450111 42114185088 42125830096 :=
  .leaf slice bounds.1

end Direct300.S3618

namespace Direct300.S3619

def slice : Slice := ⟨12945450111, 12948861789, 42125830096, 42137475105, 11645009⟩

theorem bounds : slice.Valid ∧ slice.pages = 213230 := by decide +kernel

def plan : Schedule 12945450111 12948861789 42125830096 42137475105 :=
  .leaf slice bounds.1

end Direct300.S3619

namespace Direct300.S3620

def slice : Slice := ⟨12948861789, 12952273425, 42137475105, 42149120114, 11645009⟩

theorem bounds : slice.Valid ∧ slice.pages = 213228 := by decide +kernel

def plan : Schedule 12948861789 12952273425 42137475105 42149120114 :=
  .leaf slice bounds.1

end Direct300.S3620

namespace Direct300.S3621

def slice : Slice := ⟨12952273425, 12955685020, 42149120114, 42160765127, 11645013⟩

theorem bounds : slice.Valid ∧ slice.pages = 213225 := by decide +kernel

def plan : Schedule 12952273425 12955685020 42149120114 42160765127 :=
  .leaf slice bounds.1

end Direct300.S3621

namespace Direct300.S3622

def slice : Slice := ⟨12955685020, 12959096572, 42160765127, 42172410135, 11645008⟩

theorem bounds : slice.Valid ∧ slice.pages = 213222 := by decide +kernel

def plan : Schedule 12955685020 12959096572 42160765127 42172410135 :=
  .leaf slice bounds.1

end Direct300.S3622

namespace Direct300.S3623

def slice : Slice := ⟨12959096572, 12962508082, 42172410135, 42184055142, 11645007⟩

theorem bounds : slice.Valid ∧ slice.pages = 213220 := by decide +kernel

def plan : Schedule 12959096572 12962508082 42172410135 42184055142 :=
  .leaf slice bounds.1

end Direct300.S3623

namespace Direct300.S3624

def slice : Slice := ⟨12962508082, 12965919551, 42184055142, 42195700153, 11645011⟩

theorem bounds : slice.Valid ∧ slice.pages = 213217 := by decide +kernel

def plan : Schedule 12962508082 12965919551 42184055142 42195700153 :=
  .leaf slice bounds.1

end Direct300.S3624

namespace Direct300.S3625

def slice : Slice := ⟨12965919551, 12969330978, 42195700153, 42207345163, 11645010⟩

theorem bounds : slice.Valid ∧ slice.pages = 213215 := by decide +kernel

def plan : Schedule 12965919551 12969330978 42195700153 42207345163 :=
  .leaf slice bounds.1

end Direct300.S3625

namespace Direct300.S3626

def slice : Slice := ⟨12969330978, 12972742363, 42207345163, 42218990172, 11645009⟩

theorem bounds : slice.Valid ∧ slice.pages = 213212 := by decide +kernel

def plan : Schedule 12969330978 12972742363 42207345163 42218990172 :=
  .leaf slice bounds.1

end Direct300.S3626

namespace Direct300.S3627

def slice : Slice := ⟨12972742363, 12976153706, 42218990172, 42230635181, 11645009⟩

theorem bounds : slice.Valid ∧ slice.pages = 213209 := by decide +kernel

def plan : Schedule 12972742363 12976153706 42218990172 42230635181 :=
  .leaf slice bounds.1

end Direct300.S3627

namespace Direct300.S3628

def slice : Slice := ⟨12976153706, 12979565007, 42230635181, 42242280190, 11645009⟩

theorem bounds : slice.Valid ∧ slice.pages = 213207 := by decide +kernel

def plan : Schedule 12976153706 12979565007 42230635181 42242280190 :=
  .leaf slice bounds.1

end Direct300.S3628

namespace Direct300.S3629

def slice : Slice := ⟨12979565007, 12982976267, 42242280190, 42253925200, 11645010⟩

theorem bounds : slice.Valid ∧ slice.pages = 213204 := by decide +kernel

def plan : Schedule 12979565007 12982976267 42242280190 42253925200 :=
  .leaf slice bounds.1

end Direct300.S3629

namespace Direct300.S3630

def slice : Slice := ⟨12982976267, 12986387485, 42253925200, 42265570210, 11645010⟩

theorem bounds : slice.Valid ∧ slice.pages = 213202 := by decide +kernel

def plan : Schedule 12982976267 12986387485 42253925200 42265570210 :=
  .leaf slice bounds.1

end Direct300.S3630

namespace Direct300.S3631

def slice : Slice := ⟨12986387485, 12989798661, 42265570210, 42277215221, 11645011⟩

theorem bounds : slice.Valid ∧ slice.pages = 213199 := by decide +kernel

def plan : Schedule 12986387485 12989798661 42265570210 42277215221 :=
  .leaf slice bounds.1

end Direct300.S3631

namespace Direct300.S3632

def slice : Slice := ⟨12989798661, 12993209795, 42277215221, 42288860229, 11645008⟩

theorem bounds : slice.Valid ∧ slice.pages = 213196 := by decide +kernel

def plan : Schedule 12989798661 12993209795 42277215221 42288860229 :=
  .leaf slice bounds.1

end Direct300.S3632

namespace Direct300.S3633

def slice : Slice := ⟨12993209795, 12996620887, 42288860229, 42300505237, 11645008⟩

theorem bounds : slice.Valid ∧ slice.pages = 213194 := by decide +kernel

def plan : Schedule 12993209795 12996620887 42288860229 42300505237 :=
  .leaf slice bounds.1

end Direct300.S3633

namespace Direct300.S3634

def slice : Slice := ⟨12996620887, 13000031938, 42300505237, 42312150248, 11645011⟩

theorem bounds : slice.Valid ∧ slice.pages = 213191 := by decide +kernel

def plan : Schedule 12996620887 13000031938 42300505237 42312150248 :=
  .leaf slice bounds.1

end Direct300.S3634

namespace Direct300.S3635

def slice : Slice := ⟨13000031938, 13003442947, 42312150248, 42323795257, 11645009⟩

theorem bounds : slice.Valid ∧ slice.pages = 213189 := by decide +kernel

def plan : Schedule 13000031938 13003442947 42312150248 42323795257 :=
  .leaf slice bounds.1

end Direct300.S3635

namespace Direct300.S3636

def slice : Slice := ⟨13003442947, 13006853914, 42323795257, 42335440266, 11645009⟩

theorem bounds : slice.Valid ∧ slice.pages = 213186 := by decide +kernel

def plan : Schedule 13003442947 13006853914 42323795257 42335440266 :=
  .leaf slice bounds.1

end Direct300.S3636

namespace Direct300.S3637

def slice : Slice := ⟨13006853914, 13010264840, 42335440266, 42347085276, 11645010⟩

theorem bounds : slice.Valid ∧ slice.pages = 213183 := by decide +kernel

def plan : Schedule 13006853914 13010264840 42335440266 42347085276 :=
  .leaf slice bounds.1

end Direct300.S3637

namespace Direct300.S3638

def slice : Slice := ⟨13010264840, 13013675724, 42347085276, 42358730286, 11645010⟩

theorem bounds : slice.Valid ∧ slice.pages = 213181 := by decide +kernel

def plan : Schedule 13010264840 13013675724 42347085276 42358730286 :=
  .leaf slice bounds.1

end Direct300.S3638

namespace Direct300.S3639

def slice : Slice := ⟨13013675724, 13017086566, 42358730286, 42370375295, 11645009⟩

theorem bounds : slice.Valid ∧ slice.pages = 213178 := by decide +kernel

def plan : Schedule 13013675724 13017086566 42358730286 42370375295 :=
  .leaf slice bounds.1

end Direct300.S3639

namespace Direct300.S3640

def slice : Slice := ⟨13017086566, 13020497367, 42370375295, 42382020306, 11645011⟩

theorem bounds : slice.Valid ∧ slice.pages = 213176 := by decide +kernel

def plan : Schedule 13017086566 13020497367 42370375295 42382020306 :=
  .leaf slice bounds.1

end Direct300.S3640

namespace Direct300.S3641

def slice : Slice := ⟨13020497367, 13023908125, 42382020306, 42393665312, 11645006⟩

theorem bounds : slice.Valid ∧ slice.pages = 213173 := by decide +kernel

def plan : Schedule 13020497367 13023908125 42382020306 42393665312 :=
  .leaf slice bounds.1

end Direct300.S3641

namespace Direct300.S3642

def slice : Slice := ⟨13023908125, 13027318843, 42393665312, 42405310324, 11645012⟩

theorem bounds : slice.Valid ∧ slice.pages = 213170 := by decide +kernel

def plan : Schedule 13023908125 13027318843 42393665312 42405310324 :=
  .leaf slice bounds.1

end Direct300.S3642

namespace Direct300.S3643

def slice : Slice := ⟨13027318843, 13030729518, 42405310324, 42416955332, 11645008⟩

theorem bounds : slice.Valid ∧ slice.pages = 213168 := by decide +kernel

def plan : Schedule 13027318843 13030729518 42405310324 42416955332 :=
  .leaf slice bounds.1

end Direct300.S3643

namespace Direct300.S3644

def slice : Slice := ⟨13030729518, 13034140152, 42416955332, 42428600340, 11645008⟩

theorem bounds : slice.Valid ∧ slice.pages = 213165 := by decide +kernel

def plan : Schedule 13030729518 13034140152 42416955332 42428600340 :=
  .leaf slice bounds.1

end Direct300.S3644

namespace Direct300.S3645

def slice : Slice := ⟨13034140152, 13037550745, 42428600340, 42440245352, 11645012⟩

theorem bounds : slice.Valid ∧ slice.pages = 213163 := by decide +kernel

def plan : Schedule 13034140152 13037550745 42428600340 42440245352 :=
  .leaf slice bounds.1

end Direct300.S3645

namespace Direct300.S3646

def slice : Slice := ⟨13037550745, 13040961296, 42440245352, 42451890362, 11645010⟩

theorem bounds : slice.Valid ∧ slice.pages = 213160 := by decide +kernel

def plan : Schedule 13037550745 13040961296 42440245352 42451890362 :=
  .leaf slice bounds.1

end Direct300.S3646

namespace Direct300.S3647

def slice : Slice := ⟨13040961296, 13044371805, 42451890362, 42463535370, 11645008⟩

theorem bounds : slice.Valid ∧ slice.pages = 213157 := by decide +kernel

def plan : Schedule 13040961296 13044371805 42451890362 42463535370 :=
  .leaf slice bounds.1

end Direct300.S3647

namespace Direct300.S3648

def slice : Slice := ⟨13044371805, 13047782273, 42463535370, 42475180381, 11645011⟩

theorem bounds : slice.Valid ∧ slice.pages = 213155 := by decide +kernel

def plan : Schedule 13044371805 13047782273 42463535370 42475180381 :=
  .leaf slice bounds.1

end Direct300.S3648

namespace Direct300.S3649

def slice : Slice := ⟨13047782273, 13051192699, 42475180381, 42486825390, 11645009⟩

theorem bounds : slice.Valid ∧ slice.pages = 213152 := by decide +kernel

def plan : Schedule 13047782273 13051192699 42475180381 42486825390 :=
  .leaf slice bounds.1

end Direct300.S3649

namespace Direct300.S3650

def slice : Slice := ⟨13051192699, 13054603083, 42486825390, 42498470397, 11645007⟩

theorem bounds : slice.Valid ∧ slice.pages = 213149 := by decide +kernel

def plan : Schedule 13051192699 13054603083 42486825390 42498470397 :=
  .leaf slice bounds.1

end Direct300.S3650

namespace Direct300.S3651

def slice : Slice := ⟨13054603083, 13058013426, 42498470397, 42510115407, 11645010⟩

theorem bounds : slice.Valid ∧ slice.pages = 213147 := by decide +kernel

def plan : Schedule 13054603083 13058013426 42498470397 42510115407 :=
  .leaf slice bounds.1

end Direct300.S3651

namespace Direct300.S3652

def slice : Slice := ⟨13058013426, 13061423728, 42510115407, 42521760417, 11645010⟩

theorem bounds : slice.Valid ∧ slice.pages = 213144 := by decide +kernel

def plan : Schedule 13058013426 13061423728 42510115407 42521760417 :=
  .leaf slice bounds.1

end Direct300.S3652

namespace Direct300.S3653

def slice : Slice := ⟨13061423728, 13064833988, 42521760417, 42533405426, 11645009⟩

theorem bounds : slice.Valid ∧ slice.pages = 213142 := by decide +kernel

def plan : Schedule 13061423728 13064833988 42521760417 42533405426 :=
  .leaf slice bounds.1

end Direct300.S3653

namespace Direct300.S3654

def slice : Slice := ⟨13064833988, 13068244207, 42533405426, 42545050436, 11645010⟩

theorem bounds : slice.Valid ∧ slice.pages = 213139 := by decide +kernel

def plan : Schedule 13064833988 13068244207 42533405426 42545050436 :=
  .leaf slice bounds.1

end Direct300.S3654

namespace Direct300.S3655

def slice : Slice := ⟨13068244207, 13071654384, 42545050436, 42556695445, 11645009⟩

theorem bounds : slice.Valid ∧ slice.pages = 213137 := by decide +kernel

def plan : Schedule 13068244207 13071654384 42545050436 42556695445 :=
  .leaf slice bounds.1

end Direct300.S3655

namespace Direct300.S3656

def slice : Slice := ⟨13071654384, 13075064520, 42556695445, 42568340457, 11645012⟩

theorem bounds : slice.Valid ∧ slice.pages = 213134 := by decide +kernel

def plan : Schedule 13071654384 13075064520 42556695445 42568340457 :=
  .leaf slice bounds.1

end Direct300.S3656

namespace Direct300.S3657

def slice : Slice := ⟨13075064520, 13078474614, 42568340457, 42579985465, 11645008⟩

theorem bounds : slice.Valid ∧ slice.pages = 213131 := by decide +kernel

def plan : Schedule 13075064520 13078474614 42568340457 42579985465 :=
  .leaf slice bounds.1

end Direct300.S3657

namespace Direct300.S3658

def slice : Slice := ⟨13078474614, 13081884666, 42579985465, 42591630472, 11645007⟩

theorem bounds : slice.Valid ∧ slice.pages = 213129 := by decide +kernel

def plan : Schedule 13078474614 13081884666 42579985465 42591630472 :=
  .leaf slice bounds.1

end Direct300.S3658

namespace Direct300.S3659

def slice : Slice := ⟨13081884666, 13085294678, 42591630472, 42603275483, 11645011⟩

theorem bounds : slice.Valid ∧ slice.pages = 213126 := by decide +kernel

def plan : Schedule 13081884666 13085294678 42591630472 42603275483 :=
  .leaf slice bounds.1

end Direct300.S3659

namespace Direct300.S3660

def slice : Slice := ⟨13085294678, 13088704648, 42603275483, 42614920493, 11645010⟩

theorem bounds : slice.Valid ∧ slice.pages = 213124 := by decide +kernel

def plan : Schedule 13085294678 13088704648 42603275483 42614920493 :=
  .leaf slice bounds.1

end Direct300.S3660

namespace Direct300.S3661

def slice : Slice := ⟨13088704648, 13092114576, 42614920493, 42626565502, 11645009⟩

theorem bounds : slice.Valid ∧ slice.pages = 213121 := by decide +kernel

def plan : Schedule 13088704648 13092114576 42614920493 42626565502 :=
  .leaf slice bounds.1

end Direct300.S3661

namespace Direct300.S3662

def slice : Slice := ⟨13092114576, 13095524463, 42626565502, 42638210511, 11645009⟩

theorem bounds : slice.Valid ∧ slice.pages = 213118 := by decide +kernel

def plan : Schedule 13092114576 13095524463 42626565502 42638210511 :=
  .leaf slice bounds.1

end Direct300.S3662

namespace Direct300.S3663

def slice : Slice := ⟨13095524463, 13098934309, 42638210511, 42649855521, 11645010⟩

theorem bounds : slice.Valid ∧ slice.pages = 213116 := by decide +kernel

def plan : Schedule 13095524463 13098934309 42638210511 42649855521 :=
  .leaf slice bounds.1

end Direct300.S3663

namespace Direct300.S3664

def slice : Slice := ⟨13098934309, 13102344113, 42649855521, 42661500528, 11645007⟩

theorem bounds : slice.Valid ∧ slice.pages = 213113 := by decide +kernel

def plan : Schedule 13098934309 13102344113 42649855521 42661500528 :=
  .leaf slice bounds.1

end Direct300.S3664

namespace Direct300.S3665

def slice : Slice := ⟨13102344113, 13105753876, 42661500528, 42673145538, 11645010⟩

theorem bounds : slice.Valid ∧ slice.pages = 213111 := by decide +kernel

def plan : Schedule 13102344113 13105753876 42661500528 42673145538 :=
  .leaf slice bounds.1

end Direct300.S3665

namespace Direct300.S3666

def slice : Slice := ⟨13105753876, 13109163598, 42673145538, 42684790549, 11645011⟩

theorem bounds : slice.Valid ∧ slice.pages = 213108 := by decide +kernel

def plan : Schedule 13105753876 13109163598 42673145538 42684790549 :=
  .leaf slice bounds.1

end Direct300.S3666

namespace Direct300.S3667

def slice : Slice := ⟨13109163598, 13112573279, 42684790549, 42696435560, 11645011⟩

theorem bounds : slice.Valid ∧ slice.pages = 213106 := by decide +kernel

def plan : Schedule 13109163598 13112573279 42684790549 42696435560 :=
  .leaf slice bounds.1

end Direct300.S3667

namespace Direct300.S3668

def slice : Slice := ⟨13112573279, 13115982918, 42696435560, 42708080570, 11645010⟩

theorem bounds : slice.Valid ∧ slice.pages = 213103 := by decide +kernel

def plan : Schedule 13112573279 13115982918 42696435560 42708080570 :=
  .leaf slice bounds.1

end Direct300.S3668

namespace Direct300.S3669

def slice : Slice := ⟨13115982918, 13119392515, 42708080570, 42719725576, 11645006⟩

theorem bounds : slice.Valid ∧ slice.pages = 213100 := by decide +kernel

def plan : Schedule 13115982918 13119392515 42708080570 42719725576 :=
  .leaf slice bounds.1

end Direct300.S3669

namespace Direct300.S3670

def slice : Slice := ⟨13119392515, 13122802072, 42719725576, 42731370588, 11645012⟩

theorem bounds : slice.Valid ∧ slice.pages = 213098 := by decide +kernel

def plan : Schedule 13119392515 13122802072 42719725576 42731370588 :=
  .leaf slice bounds.1

end Direct300.S3670

namespace Direct300.S3671

def slice : Slice := ⟨13122802072, 13126211587, 42731370588, 42743015597, 11645009⟩

theorem bounds : slice.Valid ∧ slice.pages = 213095 := by decide +kernel

def plan : Schedule 13122802072 13126211587 42731370588 42743015597 :=
  .leaf slice bounds.1

end Direct300.S3671

namespace Direct300.S3672

def slice : Slice := ⟨13126211587, 13129621061, 42743015597, 42754660606, 11645009⟩

theorem bounds : slice.Valid ∧ slice.pages = 213093 := by decide +kernel

def plan : Schedule 13126211587 13129621061 42743015597 42754660606 :=
  .leaf slice bounds.1

end Direct300.S3672

namespace Direct300.S3673

def slice : Slice := ⟨13129621061, 13133030493, 42754660606, 42766305614, 11645008⟩

theorem bounds : slice.Valid ∧ slice.pages = 213090 := by decide +kernel

def plan : Schedule 13129621061 13133030493 42754660606 42766305614 :=
  .leaf slice bounds.1

end Direct300.S3673

namespace Direct300.S3674

def slice : Slice := ⟨13133030493, 13136439885, 42766305614, 42777950625, 11645011⟩

theorem bounds : slice.Valid ∧ slice.pages = 213087 := by decide +kernel

def plan : Schedule 13133030493 13136439885 42766305614 42777950625 :=
  .leaf slice bounds.1

end Direct300.S3674

namespace Direct300.S3675

def slice : Slice := ⟨13136439885, 13139849235, 42777950625, 42789595634, 11645009⟩

theorem bounds : slice.Valid ∧ slice.pages = 213085 := by decide +kernel

def plan : Schedule 13136439885 13139849235 42777950625 42789595634 :=
  .leaf slice bounds.1

end Direct300.S3675

namespace Direct300.S3676

def slice : Slice := ⟨13139849235, 13143258544, 42789595634, 42801240643, 11645009⟩

theorem bounds : slice.Valid ∧ slice.pages = 213082 := by decide +kernel

def plan : Schedule 13139849235 13143258544 42789595634 42801240643 :=
  .leaf slice bounds.1

end Direct300.S3676

namespace Direct300.S3677

def slice : Slice := ⟨13143258544, 13146667812, 42801240643, 42812885654, 11645011⟩

theorem bounds : slice.Valid ∧ slice.pages = 213080 := by decide +kernel

def plan : Schedule 13143258544 13146667812 42801240643 42812885654 :=
  .leaf slice bounds.1

end Direct300.S3677

namespace Direct300.S3678

def slice : Slice := ⟨13146667812, 13150077038, 42812885654, 42824530661, 11645007⟩

theorem bounds : slice.Valid ∧ slice.pages = 213077 := by decide +kernel

def plan : Schedule 13146667812 13150077038 42812885654 42824530661 :=
  .leaf slice bounds.1

end Direct300.S3678

namespace Direct300.S3679

def slice : Slice := ⟨13150077038, 13153486224, 42824530661, 42836175673, 11645012⟩

theorem bounds : slice.Valid ∧ slice.pages = 213075 := by decide +kernel

def plan : Schedule 13150077038 13153486224 42824530661 42836175673 :=
  .leaf slice bounds.1

end Direct300.S3679

namespace Direct300.S3680

def slice : Slice := ⟨13153486224, 13156895368, 42836175673, 42847820682, 11645009⟩

theorem bounds : slice.Valid ∧ slice.pages = 213072 := by decide +kernel

def plan : Schedule 13153486224 13156895368 42836175673 42847820682 :=
  .leaf slice bounds.1

end Direct300.S3680

namespace Direct300.S3681

def slice : Slice := ⟨13156895368, 13160304471, 42847820682, 42859465691, 11645009⟩

theorem bounds : slice.Valid ∧ slice.pages = 213069 := by decide +kernel

def plan : Schedule 13156895368 13160304471 42847820682 42859465691 :=
  .leaf slice bounds.1

end Direct300.S3681

namespace Direct300.S3682

def slice : Slice := ⟨13160304471, 13163713533, 42859465691, 42871110701, 11645010⟩

theorem bounds : slice.Valid ∧ slice.pages = 213067 := by decide +kernel

def plan : Schedule 13160304471 13163713533 42859465691 42871110701 :=
  .leaf slice bounds.1

end Direct300.S3682

namespace Direct300.S3683

def slice : Slice := ⟨13163713533, 13167122553, 42871110701, 42882755708, 11645007⟩

theorem bounds : slice.Valid ∧ slice.pages = 213064 := by decide +kernel

def plan : Schedule 13163713533 13167122553 42871110701 42882755708 :=
  .leaf slice bounds.1

end Direct300.S3683

namespace Direct300.S3684

def slice : Slice := ⟨13167122553, 13170531533, 42882755708, 42894400719, 11645011⟩

theorem bounds : slice.Valid ∧ slice.pages = 213062 := by decide +kernel

def plan : Schedule 13167122553 13170531533 42882755708 42894400719 :=
  .leaf slice bounds.1

end Direct300.S3684

namespace Direct300.S3685

def slice : Slice := ⟨13170531533, 13173940472, 42894400719, 42906045730, 11645011⟩

theorem bounds : slice.Valid ∧ slice.pages = 213059 := by decide +kernel

def plan : Schedule 13170531533 13173940472 42894400719 42906045730 :=
  .leaf slice bounds.1

end Direct300.S3685

namespace Direct300.S3686

def slice : Slice := ⟨13173940472, 13177349369, 42906045730, 42917690737, 11645007⟩

theorem bounds : slice.Valid ∧ slice.pages = 213057 := by decide +kernel

def plan : Schedule 13173940472 13177349369 42906045730 42917690737 :=
  .leaf slice bounds.1

end Direct300.S3686

namespace Direct300.S3687

def slice : Slice := ⟨13177349369, 13180758225, 42917690737, 42929335746, 11645009⟩

theorem bounds : slice.Valid ∧ slice.pages = 213054 := by decide +kernel

def plan : Schedule 13177349369 13180758225 42917690737 42929335746 :=
  .leaf slice bounds.1

end Direct300.S3687

namespace Direct300.S3688

def slice : Slice := ⟨13180758225, 13184167041, 42929335746, 42940980758, 11645012⟩

theorem bounds : slice.Valid ∧ slice.pages = 213051 := by decide +kernel

def plan : Schedule 13180758225 13184167041 42929335746 42940980758 :=
  .leaf slice bounds.1

end Direct300.S3688

namespace Direct300.S3689

def slice : Slice := ⟨13184167041, 13187575815, 42940980758, 42952625766, 11645008⟩

theorem bounds : slice.Valid ∧ slice.pages = 213049 := by decide +kernel

def plan : Schedule 13184167041 13187575815 42940980758 42952625766 :=
  .leaf slice bounds.1

end Direct300.S3689

namespace Direct300.S3690

def slice : Slice := ⟨13187575815, 13190984548, 42952625766, 42964270776, 11645010⟩

theorem bounds : slice.Valid ∧ slice.pages = 213046 := by decide +kernel

def plan : Schedule 13187575815 13190984548 42952625766 42964270776 :=
  .leaf slice bounds.1

end Direct300.S3690

namespace Direct300.S3691

def slice : Slice := ⟨13190984548, 13194393240, 42964270776, 42975915784, 11645008⟩

theorem bounds : slice.Valid ∧ slice.pages = 213044 := by decide +kernel

def plan : Schedule 13190984548 13194393240 42964270776 42975915784 :=
  .leaf slice bounds.1

end Direct300.S3691

namespace Direct300.S3692

def slice : Slice := ⟨13194393240, 13197801891, 42975915784, 42987560793, 11645009⟩

theorem bounds : slice.Valid ∧ slice.pages = 213041 := by decide +kernel

def plan : Schedule 13194393240 13197801891 42975915784 42987560793 :=
  .leaf slice bounds.1

end Direct300.S3692

namespace Direct300.S3693

def slice : Slice := ⟨13197801891, 13201210501, 42987560793, 42999205803, 11645010⟩

theorem bounds : slice.Valid ∧ slice.pages = 213039 := by decide +kernel

def plan : Schedule 13197801891 13201210501 42987560793 42999205803 :=
  .leaf slice bounds.1

end Direct300.S3693

namespace Direct300.S3694

def slice : Slice := ⟨13201210501, 13204619070, 42999205803, 43010850812, 11645009⟩

theorem bounds : slice.Valid ∧ slice.pages = 213036 := by decide +kernel

def plan : Schedule 13201210501 13204619070 42999205803 43010850812 :=
  .leaf slice bounds.1

end Direct300.S3694

namespace Direct300.S3695

def slice : Slice := ⟨13204619070, 13208027598, 43010850812, 43022495822, 11645010⟩

theorem bounds : slice.Valid ∧ slice.pages = 213033 := by decide +kernel

def plan : Schedule 13204619070 13208027598 43010850812 43022495822 :=
  .leaf slice bounds.1

end Direct300.S3695

namespace Direct300.S3696

def slice : Slice := ⟨13208027598, 13211436086, 43022495822, 43034140834, 11645012⟩

theorem bounds : slice.Valid ∧ slice.pages = 213031 := by decide +kernel

def plan : Schedule 13208027598 13211436086 43022495822 43034140834 :=
  .leaf slice bounds.1

end Direct300.S3696

namespace Direct300.S3697

def slice : Slice := ⟨13211436086, 13214844532, 43034140834, 43045785842, 11645008⟩

theorem bounds : slice.Valid ∧ slice.pages = 213028 := by decide +kernel

def plan : Schedule 13211436086 13214844532 43034140834 43045785842 :=
  .leaf slice bounds.1

end Direct300.S3697

namespace Direct300.S3698

def slice : Slice := ⟨13214844532, 13218252937, 43045785842, 43057430851, 11645009⟩

theorem bounds : slice.Valid ∧ slice.pages = 213026 := by decide +kernel

def plan : Schedule 13214844532 13218252937 43045785842 43057430851 :=
  .leaf slice bounds.1

end Direct300.S3698

namespace Direct300.S3699

def slice : Slice := ⟨13218252937, 13221661301, 43057430851, 43069075859, 11645008⟩

theorem bounds : slice.Valid ∧ slice.pages = 213023 := by decide +kernel

def plan : Schedule 13218252937 13221661301 43057430851 43069075859 :=
  .leaf slice bounds.1

end Direct300.S3699

namespace Direct300.S3700

def slice : Slice := ⟨13221661301, 13225069625, 43069075859, 43080720872, 11645013⟩

theorem bounds : slice.Valid ∧ slice.pages = 213021 := by decide +kernel

def plan : Schedule 13221661301 13225069625 43069075859 43080720872 :=
  .leaf slice bounds.1

end Direct300.S3700

namespace Direct300.G37

def b18 : Schedule 12884032724 13225069625 41916219927 43080720872 :=
  (.join
    (.join
      (.join
        (.join
          (.join
            (.join
              S3601.plan
              (.join S3602.plan S3603.plan))
            (.join
              S3604.plan
              (.join S3605.plan S3606.plan)))
          (.join
            (.join
              S3607.plan
              (.join S3608.plan S3609.plan))
            (.join
              S3610.plan
              (.join S3611.plan S3612.plan))))
        (.join
          (.join
            (.join
              S3613.plan
              (.join S3614.plan S3615.plan))
            (.join
              S3616.plan
              (.join S3617.plan S3618.plan)))
          (.join
            (.join
              S3619.plan
              (.join S3620.plan S3621.plan))
            (.join
              (.join S3622.plan S3623.plan)
              (.join S3624.plan S3625.plan)))))
      (.join
        (.join
          (.join
            (.join
              S3626.plan
              (.join S3627.plan S3628.plan))
            (.join
              S3629.plan
              (.join S3630.plan S3631.plan)))
          (.join
            (.join
              S3632.plan
              (.join S3633.plan S3634.plan))
            (.join
              S3635.plan
              (.join S3636.plan S3637.plan))))
        (.join
          (.join
            (.join
              S3638.plan
              (.join S3639.plan S3640.plan))
            (.join
              S3641.plan
              (.join S3642.plan S3643.plan)))
          (.join
            (.join
              S3644.plan
              (.join S3645.plan S3646.plan))
            (.join
              (.join S3647.plan S3648.plan)
              (.join S3649.plan S3650.plan))))))
    (.join
      (.join
        (.join
          (.join
            (.join
              S3651.plan
              (.join S3652.plan S3653.plan))
            (.join
              S3654.plan
              (.join S3655.plan S3656.plan)))
          (.join
            (.join
              S3657.plan
              (.join S3658.plan S3659.plan))
            (.join
              S3660.plan
              (.join S3661.plan S3662.plan))))
        (.join
          (.join
            (.join
              S3663.plan
              (.join S3664.plan S3665.plan))
            (.join
              S3666.plan
              (.join S3667.plan S3668.plan)))
          (.join
            (.join
              S3669.plan
              (.join S3670.plan S3671.plan))
            (.join
              (.join S3672.plan S3673.plan)
              (.join S3674.plan S3675.plan)))))
      (.join
        (.join
          (.join
            (.join
              S3676.plan
              (.join S3677.plan S3678.plan))
            (.join
              S3679.plan
              (.join S3680.plan S3681.plan)))
          (.join
            (.join
              S3682.plan
              (.join S3683.plan S3684.plan))
            (.join
              S3685.plan
              (.join S3686.plan S3687.plan))))
        (.join
          (.join
            (.join
              S3688.plan
              (.join S3689.plan S3690.plan))
            (.join
              S3691.plan
              (.join S3692.plan S3693.plan)))
          (.join
            (.join
              S3694.plan
              (.join S3695.plan S3696.plan))
            (.join
              (.join S3697.plan S3698.plan)
              (.join S3699.plan S3700.plan)))))))

end Direct300.G37
