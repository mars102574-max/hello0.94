import Direct300.Schedule

namespace Direct300.S7101

def slice : Slice := ⟨24630250727, 24633562768, 82670859063, 82682503014, 11643951⟩

theorem bounds : slice.Valid ∧ slice.pages = 207003 := by decide +kernel

def plan : Schedule 24630250727 24633562768 82670859063 82682503014 :=
  .leaf slice bounds.1

end Direct300.S7101

namespace Direct300.S7102

def slice : Slice := ⟨24633562768, 24636874788, 82682503014, 82694146962, 11643948⟩

theorem bounds : slice.Valid ∧ slice.pages = 207002 := by decide +kernel

def plan : Schedule 24633562768 24636874788 82682503014 82694146962 :=
  .leaf slice bounds.1

end Direct300.S7102

namespace Direct300.S7103

def slice : Slice := ⟨24636874788, 24640186788, 82694146962, 82705790911, 11643949⟩

theorem bounds : slice.Valid ∧ slice.pages = 207000 := by decide +kernel

def plan : Schedule 24636874788 24640186788 82694146962 82705790911 :=
  .leaf slice bounds.1

end Direct300.S7103

namespace Direct300.S7104

def slice : Slice := ⟨24640186788, 24643498769, 82705790911, 82717434864, 11643953⟩

theorem bounds : slice.Valid ∧ slice.pages = 206999 := by decide +kernel

def plan : Schedule 24640186788 24643498769 82705790911 82717434864 :=
  .leaf slice bounds.1

end Direct300.S7104

namespace Direct300.S7105

def slice : Slice := ⟨24643498769, 24646810728, 82717434864, 82729078810, 11643946⟩

theorem bounds : slice.Valid ∧ slice.pages = 206998 := by decide +kernel

def plan : Schedule 24643498769 24646810728 82717434864 82729078810 :=
  .leaf slice bounds.1

end Direct300.S7105

namespace Direct300.S7106

def slice : Slice := ⟨24646810728, 24650122668, 82729078810, 82740722761, 11643951⟩

theorem bounds : slice.Valid ∧ slice.pages = 206997 := by decide +kernel

def plan : Schedule 24646810728 24650122668 82729078810 82740722761 :=
  .leaf slice bounds.1

end Direct300.S7106

namespace Direct300.S7107

def slice : Slice := ⟨24650122668, 24653434588, 82740722761, 82752366711, 11643950⟩

theorem bounds : slice.Valid ∧ slice.pages = 206995 := by decide +kernel

def plan : Schedule 24650122668 24653434588 82740722761 82752366711 :=
  .leaf slice bounds.1

end Direct300.S7107

namespace Direct300.S7108

def slice : Slice := ⟨24653434588, 24656746487, 82752366711, 82764010659, 11643948⟩

theorem bounds : slice.Valid ∧ slice.pages = 206994 := by decide +kernel

def plan : Schedule 24653434588 24656746487 82752366711 82764010659 :=
  .leaf slice bounds.1

end Direct300.S7108

namespace Direct300.S7109

def slice : Slice := ⟨24656746487, 24660058367, 82764010659, 82775654611, 11643952⟩

theorem bounds : slice.Valid ∧ slice.pages = 206993 := by decide +kernel

def plan : Schedule 24656746487 24660058367 82764010659 82775654611 :=
  .leaf slice bounds.1

end Direct300.S7109

namespace Direct300.S7110

def slice : Slice := ⟨24660058367, 24663370226, 82775654611, 82787298560, 11643949⟩

theorem bounds : slice.Valid ∧ slice.pages = 206992 := by decide +kernel

def plan : Schedule 24660058367 24663370226 82775654611 82787298560 :=
  .leaf slice bounds.1

end Direct300.S7110

namespace Direct300.S7111

def slice : Slice := ⟨24663370226, 24666682065, 82787298560, 82798942509, 11643949⟩

theorem bounds : slice.Valid ∧ slice.pages = 206990 := by decide +kernel

def plan : Schedule 24663370226 24666682065 82787298560 82798942509 :=
  .leaf slice bounds.1

end Direct300.S7111

namespace Direct300.S7112

def slice : Slice := ⟨24666682065, 24669993884, 82798942509, 82810586458, 11643949⟩

theorem bounds : slice.Valid ∧ slice.pages = 206989 := by decide +kernel

def plan : Schedule 24666682065 24669993884 82798942509 82810586458 :=
  .leaf slice bounds.1

end Direct300.S7112

namespace Direct300.S7113

def slice : Slice := ⟨24669993884, 24673305683, 82810586458, 82822230408, 11643950⟩

theorem bounds : slice.Valid ∧ slice.pages = 206988 := by decide +kernel

def plan : Schedule 24669993884 24673305683 82810586458 82822230408 :=
  .leaf slice bounds.1

end Direct300.S7113

namespace Direct300.S7114

def slice : Slice := ⟨24673305683, 24676617461, 82822230408, 82833874355, 11643947⟩

theorem bounds : slice.Valid ∧ slice.pages = 206987 := by decide +kernel

def plan : Schedule 24673305683 24676617461 82822230408 82833874355 :=
  .leaf slice bounds.1

end Direct300.S7114

namespace Direct300.S7115

def slice : Slice := ⟨24676617461, 24679929220, 82833874355, 82845518306, 11643951⟩

theorem bounds : slice.Valid ∧ slice.pages = 206985 := by decide +kernel

def plan : Schedule 24676617461 24679929220 82833874355 82845518306 :=
  .leaf slice bounds.1

end Direct300.S7115

namespace Direct300.S7116

def slice : Slice := ⟨24679929220, 24683240958, 82845518306, 82857162255, 11643949⟩

theorem bounds : slice.Valid ∧ slice.pages = 206984 := by decide +kernel

def plan : Schedule 24679929220 24683240958 82845518306 82857162255 :=
  .leaf slice bounds.1

end Direct300.S7116

namespace Direct300.S7117

def slice : Slice := ⟨24683240958, 24686552677, 82857162255, 82868806206, 11643951⟩

theorem bounds : slice.Valid ∧ slice.pages = 206983 := by decide +kernel

def plan : Schedule 24683240958 24686552677 82857162255 82868806206 :=
  .leaf slice bounds.1

end Direct300.S7117

namespace Direct300.S7118

def slice : Slice := ⟨24686552677, 24689864375, 82868806206, 82880450155, 11643949⟩

theorem bounds : slice.Valid ∧ slice.pages = 206982 := by decide +kernel

def plan : Schedule 24686552677 24689864375 82868806206 82880450155 :=
  .leaf slice bounds.1

end Direct300.S7118

namespace Direct300.S7119

def slice : Slice := ⟨24689864375, 24693176053, 82880450155, 82892094102, 11643947⟩

theorem bounds : slice.Valid ∧ slice.pages = 206980 := by decide +kernel

def plan : Schedule 24689864375 24693176053 82880450155 82892094102 :=
  .leaf slice bounds.1

end Direct300.S7119

namespace Direct300.S7120

def slice : Slice := ⟨24693176053, 24696487711, 82892094102, 82903738053, 11643951⟩

theorem bounds : slice.Valid ∧ slice.pages = 206979 := by decide +kernel

def plan : Schedule 24693176053 24696487711 82892094102 82903738053 :=
  .leaf slice bounds.1

end Direct300.S7120

namespace Direct300.S7121

def slice : Slice := ⟨24696487711, 24699799349, 82903738053, 82915382002, 11643949⟩

theorem bounds : slice.Valid ∧ slice.pages = 206978 := by decide +kernel

def plan : Schedule 24696487711 24699799349 82903738053 82915382002 :=
  .leaf slice bounds.1

end Direct300.S7121

namespace Direct300.S7122

def slice : Slice := ⟨24699799349, 24703110967, 82915382002, 82927025953, 11643951⟩

theorem bounds : slice.Valid ∧ slice.pages = 206977 := by decide +kernel

def plan : Schedule 24699799349 24703110967 82915382002 82927025953 :=
  .leaf slice bounds.1

end Direct300.S7122

namespace Direct300.S7123

def slice : Slice := ⟨24703110967, 24706422564, 82927025953, 82938669899, 11643946⟩

theorem bounds : slice.Valid ∧ slice.pages = 206975 := by decide +kernel

def plan : Schedule 24703110967 24706422564 82927025953 82938669899 :=
  .leaf slice bounds.1

end Direct300.S7123

namespace Direct300.S7124

def slice : Slice := ⟨24706422564, 24709734142, 82938669899, 82950313851, 11643952⟩

theorem bounds : slice.Valid ∧ slice.pages = 206974 := by decide +kernel

def plan : Schedule 24706422564 24709734142 82938669899 82950313851 :=
  .leaf slice bounds.1

end Direct300.S7124

namespace Direct300.S7125

def slice : Slice := ⟨24709734142, 24713045700, 82950313851, 82961957801, 11643950⟩

theorem bounds : slice.Valid ∧ slice.pages = 206973 := by decide +kernel

def plan : Schedule 24709734142 24713045700 82950313851 82961957801 :=
  .leaf slice bounds.1

end Direct300.S7125

namespace Direct300.S7126

def slice : Slice := ⟨24713045700, 24716357237, 82961957801, 82973601748, 11643947⟩

theorem bounds : slice.Valid ∧ slice.pages = 206972 := by decide +kernel

def plan : Schedule 24713045700 24716357237 82961957801 82973601748 :=
  .leaf slice bounds.1

end Direct300.S7126

namespace Direct300.S7127

def slice : Slice := ⟨24716357237, 24719668754, 82973601748, 82985245697, 11643949⟩

theorem bounds : slice.Valid ∧ slice.pages = 206970 := by decide +kernel

def plan : Schedule 24716357237 24719668754 82973601748 82985245697 :=
  .leaf slice bounds.1

end Direct300.S7127

namespace Direct300.S7128

def slice : Slice := ⟨24719668754, 24722980252, 82985245697, 82996889649, 11643952⟩

theorem bounds : slice.Valid ∧ slice.pages = 206969 := by decide +kernel

def plan : Schedule 24719668754 24722980252 82985245697 82996889649 :=
  .leaf slice bounds.1

end Direct300.S7128

namespace Direct300.S7129

def slice : Slice := ⟨24722980252, 24726291729, 82996889649, 83008533598, 11643949⟩

theorem bounds : slice.Valid ∧ slice.pages = 206968 := by decide +kernel

def plan : Schedule 24722980252 24726291729 82996889649 83008533598 :=
  .leaf slice bounds.1

end Direct300.S7129

namespace Direct300.S7130

def slice : Slice := ⟨24726291729, 24729603186, 83008533598, 83020177546, 11643948⟩

theorem bounds : slice.Valid ∧ slice.pages = 206967 := by decide +kernel

def plan : Schedule 24726291729 24729603186 83008533598 83020177546 :=
  .leaf slice bounds.1

end Direct300.S7130

namespace Direct300.S7131

def slice : Slice := ⟨24729603186, 24732914623, 83020177546, 83031821496, 11643950⟩

theorem bounds : slice.Valid ∧ slice.pages = 206965 := by decide +kernel

def plan : Schedule 24729603186 24732914623 83020177546 83031821496 :=
  .leaf slice bounds.1

end Direct300.S7131

namespace Direct300.S7132

def slice : Slice := ⟨24732914623, 24736226040, 83031821496, 83043465445, 11643949⟩

theorem bounds : slice.Valid ∧ slice.pages = 206964 := by decide +kernel

def plan : Schedule 24732914623 24736226040 83031821496 83043465445 :=
  .leaf slice bounds.1

end Direct300.S7132

namespace Direct300.S7133

def slice : Slice := ⟨24736226040, 24739537437, 83043465445, 83055109394, 11643949⟩

theorem bounds : slice.Valid ∧ slice.pages = 206963 := by decide +kernel

def plan : Schedule 24736226040 24739537437 83043465445 83055109394 :=
  .leaf slice bounds.1

end Direct300.S7133

namespace Direct300.S7134

def slice : Slice := ⟨24739537437, 24742848814, 83055109394, 83066753344, 11643950⟩

theorem bounds : slice.Valid ∧ slice.pages = 206962 := by decide +kernel

def plan : Schedule 24739537437 24742848814 83055109394 83066753344 :=
  .leaf slice bounds.1

end Direct300.S7134

namespace Direct300.S7135

def slice : Slice := ⟨24742848814, 24746160171, 83066753344, 83078397294, 11643950⟩

theorem bounds : slice.Valid ∧ slice.pages = 206960 := by decide +kernel

def plan : Schedule 24742848814 24746160171 83066753344 83078397294 :=
  .leaf slice bounds.1

end Direct300.S7135

namespace Direct300.S7136

def slice : Slice := ⟨24746160171, 24749471508, 83078397294, 83090041245, 11643951⟩

theorem bounds : slice.Valid ∧ slice.pages = 206959 := by decide +kernel

def plan : Schedule 24746160171 24749471508 83078397294 83090041245 :=
  .leaf slice bounds.1

end Direct300.S7136

namespace Direct300.S7137

def slice : Slice := ⟨24749471508, 24752782824, 83090041245, 83101685191, 11643946⟩

theorem bounds : slice.Valid ∧ slice.pages = 206958 := by decide +kernel

def plan : Schedule 24749471508 24752782824 83090041245 83101685191 :=
  .leaf slice bounds.1

end Direct300.S7137

namespace Direct300.S7138

def slice : Slice := ⟨24752782824, 24756094121, 83101685191, 83113329142, 11643951⟩

theorem bounds : slice.Valid ∧ slice.pages = 206957 := by decide +kernel

def plan : Schedule 24752782824 24756094121 83101685191 83113329142 :=
  .leaf slice bounds.1

end Direct300.S7138

namespace Direct300.S7139

def slice : Slice := ⟨24756094121, 24759405398, 83113329142, 83124973093, 11643951⟩

theorem bounds : slice.Valid ∧ slice.pages = 206955 := by decide +kernel

def plan : Schedule 24756094121 24759405398 83113329142 83124973093 :=
  .leaf slice bounds.1

end Direct300.S7139

namespace Direct300.S7140

def slice : Slice := ⟨24759405398, 24762716654, 83124973093, 83136617040, 11643947⟩

theorem bounds : slice.Valid ∧ slice.pages = 206954 := by decide +kernel

def plan : Schedule 24759405398 24762716654 83124973093 83136617040 :=
  .leaf slice bounds.1

end Direct300.S7140

namespace Direct300.S7141

def slice : Slice := ⟨24762716654, 24766027891, 83136617040, 83148260991, 11643951⟩

theorem bounds : slice.Valid ∧ slice.pages = 206953 := by decide +kernel

def plan : Schedule 24762716654 24766027891 83136617040 83148260991 :=
  .leaf slice bounds.1

end Direct300.S7141

namespace Direct300.S7142

def slice : Slice := ⟨24766027891, 24769339107, 83148260991, 83159904939, 11643948⟩

theorem bounds : slice.Valid ∧ slice.pages = 206951 := by decide +kernel

def plan : Schedule 24766027891 24769339107 83148260991 83159904939 :=
  .leaf slice bounds.1

end Direct300.S7142

namespace Direct300.S7143

def slice : Slice := ⟨24769339107, 24772650304, 83159904939, 83171548890, 11643951⟩

theorem bounds : slice.Valid ∧ slice.pages = 206950 := by decide +kernel

def plan : Schedule 24769339107 24772650304 83159904939 83171548890 :=
  .leaf slice bounds.1

end Direct300.S7143

namespace Direct300.S7144

def slice : Slice := ⟨24772650304, 24775961480, 83171548890, 83183192837, 11643947⟩

theorem bounds : slice.Valid ∧ slice.pages = 206949 := by decide +kernel

def plan : Schedule 24772650304 24775961480 83171548890 83183192837 :=
  .leaf slice bounds.1

end Direct300.S7144

namespace Direct300.S7145

def slice : Slice := ⟨24775961480, 24779272637, 83183192837, 83194836789, 11643952⟩

theorem bounds : slice.Valid ∧ slice.pages = 206948 := by decide +kernel

def plan : Schedule 24775961480 24779272637 83183192837 83194836789 :=
  .leaf slice bounds.1

end Direct300.S7145

namespace Direct300.S7146

def slice : Slice := ⟨24779272637, 24782583773, 83194836789, 83206480737, 11643948⟩

theorem bounds : slice.Valid ∧ slice.pages = 206946 := by decide +kernel

def plan : Schedule 24779272637 24782583773 83194836789 83206480737 :=
  .leaf slice bounds.1

end Direct300.S7146

namespace Direct300.S7147

def slice : Slice := ⟨24782583773, 24785894889, 83206480737, 83218124685, 11643948⟩

theorem bounds : slice.Valid ∧ slice.pages = 206945 := by decide +kernel

def plan : Schedule 24782583773 24785894889 83206480737 83218124685 :=
  .leaf slice bounds.1

end Direct300.S7147

namespace Direct300.S7148

def slice : Slice := ⟨24785894889, 24789205986, 83218124685, 83229768637, 11643952⟩

theorem bounds : slice.Valid ∧ slice.pages = 206944 := by decide +kernel

def plan : Schedule 24785894889 24789205986 83218124685 83229768637 :=
  .leaf slice bounds.1

end Direct300.S7148

namespace Direct300.S7149

def slice : Slice := ⟨24789205986, 24792517062, 83229768637, 83241412586, 11643949⟩

theorem bounds : slice.Valid ∧ slice.pages = 206943 := by decide +kernel

def plan : Schedule 24789205986 24792517062 83229768637 83241412586 :=
  .leaf slice bounds.1

end Direct300.S7149

namespace Direct300.S7150

def slice : Slice := ⟨24792517062, 24795828118, 83241412586, 83253056534, 11643948⟩

theorem bounds : slice.Valid ∧ slice.pages = 206941 := by decide +kernel

def plan : Schedule 24792517062 24795828118 83241412586 83253056534 :=
  .leaf slice bounds.1

end Direct300.S7150

namespace Direct300.S7151

def slice : Slice := ⟨24795828118, 24799139155, 83253056534, 83264700486, 11643952⟩

theorem bounds : slice.Valid ∧ slice.pages = 206940 := by decide +kernel

def plan : Schedule 24795828118 24799139155 83253056534 83264700486 :=
  .leaf slice bounds.1

end Direct300.S7151

namespace Direct300.S7152

def slice : Slice := ⟨24799139155, 24802450171, 83264700486, 83276344434, 11643948⟩

theorem bounds : slice.Valid ∧ slice.pages = 206939 := by decide +kernel

def plan : Schedule 24799139155 24802450171 83264700486 83276344434 :=
  .leaf slice bounds.1

end Direct300.S7152

namespace Direct300.S7153

def slice : Slice := ⟨24802450171, 24805761167, 83276344434, 83287988382, 11643948⟩

theorem bounds : slice.Valid ∧ slice.pages = 206938 := by decide +kernel

def plan : Schedule 24802450171 24805761167 83276344434 83287988382 :=
  .leaf slice bounds.1

end Direct300.S7153

namespace Direct300.S7154

def slice : Slice := ⟨24805761167, 24809072144, 83287988382, 83299632334, 11643952⟩

theorem bounds : slice.Valid ∧ slice.pages = 206937 := by decide +kernel

def plan : Schedule 24805761167 24809072144 83287988382 83299632334 :=
  .leaf slice bounds.1

end Direct300.S7154

namespace Direct300.S7155

def slice : Slice := ⟨24809072144, 24812383100, 83299632334, 83311276283, 11643949⟩

theorem bounds : slice.Valid ∧ slice.pages = 206935 := by decide +kernel

def plan : Schedule 24809072144 24812383100 83299632334 83311276283 :=
  .leaf slice bounds.1

end Direct300.S7155

namespace Direct300.S7156

def slice : Slice := ⟨24812383100, 24815694036, 83311276283, 83322920230, 11643947⟩

theorem bounds : slice.Valid ∧ slice.pages = 206934 := by decide +kernel

def plan : Schedule 24812383100 24815694036 83311276283 83322920230 :=
  .leaf slice bounds.1

end Direct300.S7156

namespace Direct300.S7157

def slice : Slice := ⟨24815694036, 24819004952, 83322920230, 83334564179, 11643949⟩

theorem bounds : slice.Valid ∧ slice.pages = 206933 := by decide +kernel

def plan : Schedule 24815694036 24819004952 83322920230 83334564179 :=
  .leaf slice bounds.1

end Direct300.S7157

namespace Direct300.S7158

def slice : Slice := ⟨24819004952, 24822315849, 83334564179, 83346208131, 11643952⟩

theorem bounds : slice.Valid ∧ slice.pages = 206932 := by decide +kernel

def plan : Schedule 24819004952 24822315849 83334564179 83346208131 :=
  .leaf slice bounds.1

end Direct300.S7158

namespace Direct300.S7159

def slice : Slice := ⟨24822315849, 24825626725, 83346208131, 83357852079, 11643948⟩

theorem bounds : slice.Valid ∧ slice.pages = 206930 := by decide +kernel

def plan : Schedule 24822315849 24825626725 83346208131 83357852079 :=
  .leaf slice bounds.1

end Direct300.S7159

namespace Direct300.S7160

def slice : Slice := ⟨24825626725, 24828937581, 83357852079, 83369496026, 11643947⟩

theorem bounds : slice.Valid ∧ slice.pages = 206929 := by decide +kernel

def plan : Schedule 24825626725 24828937581 83357852079 83369496026 :=
  .leaf slice bounds.1

end Direct300.S7160

namespace Direct300.S7161

def slice : Slice := ⟨24828937581, 24832248418, 83369496026, 83381139979, 11643953⟩

theorem bounds : slice.Valid ∧ slice.pages = 206928 := by decide +kernel

def plan : Schedule 24828937581 24832248418 83369496026 83381139979 :=
  .leaf slice bounds.1

end Direct300.S7161

namespace Direct300.S7162

def slice : Slice := ⟨24832248418, 24835559234, 83381139979, 83392783927, 11643948⟩

theorem bounds : slice.Valid ∧ slice.pages = 206926 := by decide +kernel

def plan : Schedule 24832248418 24835559234 83381139979 83392783927 :=
  .leaf slice bounds.1

end Direct300.S7162

namespace Direct300.S7163

def slice : Slice := ⟨24835559234, 24838870031, 83392783927, 83404427878, 11643951⟩

theorem bounds : slice.Valid ∧ slice.pages = 206925 := by decide +kernel

def plan : Schedule 24835559234 24838870031 83392783927 83404427878 :=
  .leaf slice bounds.1

end Direct300.S7163

namespace Direct300.S7164

def slice : Slice := ⟨24838870031, 24842180807, 83404427878, 83416071827, 11643949⟩

theorem bounds : slice.Valid ∧ slice.pages = 206924 := by decide +kernel

def plan : Schedule 24838870031 24842180807 83404427878 83416071827 :=
  .leaf slice bounds.1

end Direct300.S7164

namespace Direct300.S7165

def slice : Slice := ⟨24842180807, 24845491564, 83416071827, 83427715777, 11643950⟩

theorem bounds : slice.Valid ∧ slice.pages = 206923 := by decide +kernel

def plan : Schedule 24842180807 24845491564 83416071827 83427715777 :=
  .leaf slice bounds.1

end Direct300.S7165

namespace Direct300.S7166

def slice : Slice := ⟨24845491564, 24848802300, 83427715777, 83439359725, 11643948⟩

theorem bounds : slice.Valid ∧ slice.pages = 206921 := by decide +kernel

def plan : Schedule 24845491564 24848802300 83427715777 83439359725 :=
  .leaf slice bounds.1

end Direct300.S7166

namespace Direct300.S7167

def slice : Slice := ⟨24848802300, 24852113017, 83439359725, 83451003675, 11643950⟩

theorem bounds : slice.Valid ∧ slice.pages = 206920 := by decide +kernel

def plan : Schedule 24848802300 24852113017 83439359725 83451003675 :=
  .leaf slice bounds.1

end Direct300.S7167

namespace Direct300.S7168

def slice : Slice := ⟨24852113017, 24855423713, 83451003675, 83462647623, 11643948⟩

theorem bounds : slice.Valid ∧ slice.pages = 206919 := by decide +kernel

def plan : Schedule 24852113017 24855423713 83451003675 83462647623 :=
  .leaf slice bounds.1

end Direct300.S7168

namespace Direct300.S7169

def slice : Slice := ⟨24855423713, 24858734390, 83462647623, 83474291573, 11643950⟩

theorem bounds : slice.Valid ∧ slice.pages = 206918 := by decide +kernel

def plan : Schedule 24855423713 24858734390 83462647623 83474291573 :=
  .leaf slice bounds.1

end Direct300.S7169

namespace Direct300.S7170

def slice : Slice := ⟨24858734390, 24862045047, 83474291573, 83485935524, 11643951⟩

theorem bounds : slice.Valid ∧ slice.pages = 206917 := by decide +kernel

def plan : Schedule 24858734390 24862045047 83474291573 83485935524 :=
  .leaf slice bounds.1

end Direct300.S7170

namespace Direct300.S7171

def slice : Slice := ⟨24862045047, 24865355683, 83485935524, 83497579470, 11643946⟩

theorem bounds : slice.Valid ∧ slice.pages = 206915 := by decide +kernel

def plan : Schedule 24862045047 24865355683 83485935524 83497579470 :=
  .leaf slice bounds.1

end Direct300.S7171

namespace Direct300.S7172

def slice : Slice := ⟨24865355683, 24868666300, 83497579470, 83509223421, 11643951⟩

theorem bounds : slice.Valid ∧ slice.pages = 206914 := by decide +kernel

def plan : Schedule 24865355683 24868666300 83497579470 83509223421 :=
  .leaf slice bounds.1

end Direct300.S7172

namespace Direct300.S7173

def slice : Slice := ⟨24868666300, 24871976897, 83509223421, 83520867371, 11643950⟩

theorem bounds : slice.Valid ∧ slice.pages = 206913 := by decide +kernel

def plan : Schedule 24868666300 24871976897 83509223421 83520867371 :=
  .leaf slice bounds.1

end Direct300.S7173

namespace Direct300.S7174

def slice : Slice := ⟨24871976897, 24875287474, 83520867371, 83532511320, 11643949⟩

theorem bounds : slice.Valid ∧ slice.pages = 206912 := by decide +kernel

def plan : Schedule 24871976897 24875287474 83520867371 83532511320 :=
  .leaf slice bounds.1

end Direct300.S7174

namespace Direct300.S7175

def slice : Slice := ⟨24875287474, 24878598031, 83532511320, 83544155270, 11643950⟩

theorem bounds : slice.Valid ∧ slice.pages = 206910 := by decide +kernel

def plan : Schedule 24875287474 24878598031 83532511320 83544155270 :=
  .leaf slice bounds.1

end Direct300.S7175

namespace Direct300.S7176

def slice : Slice := ⟨24878598031, 24881908568, 83544155270, 83555799219, 11643949⟩

theorem bounds : slice.Valid ∧ slice.pages = 206909 := by decide +kernel

def plan : Schedule 24878598031 24881908568 83544155270 83555799219 :=
  .leaf slice bounds.1

end Direct300.S7176

namespace Direct300.S7177

def slice : Slice := ⟨24881908568, 24885219085, 83555799219, 83567443168, 11643949⟩

theorem bounds : slice.Valid ∧ slice.pages = 206908 := by decide +kernel

def plan : Schedule 24881908568 24885219085 83555799219 83567443168 :=
  .leaf slice bounds.1

end Direct300.S7177

namespace Direct300.S7178

def slice : Slice := ⟨24885219085, 24888529582, 83567443168, 83579087117, 11643949⟩

theorem bounds : slice.Valid ∧ slice.pages = 206907 := by decide +kernel

def plan : Schedule 24885219085 24888529582 83567443168 83579087117 :=
  .leaf slice bounds.1

end Direct300.S7178

namespace Direct300.S7179

def slice : Slice := ⟨24888529582, 24891840060, 83579087117, 83590731068, 11643951⟩

theorem bounds : slice.Valid ∧ slice.pages = 206905 := by decide +kernel

def plan : Schedule 24888529582 24891840060 83579087117 83590731068 :=
  .leaf slice bounds.1

end Direct300.S7179

namespace Direct300.S7180

def slice : Slice := ⟨24891840060, 24895150517, 83590731068, 83602375017, 11643949⟩

theorem bounds : slice.Valid ∧ slice.pages = 206904 := by decide +kernel

def plan : Schedule 24891840060 24895150517 83590731068 83602375017 :=
  .leaf slice bounds.1

end Direct300.S7180

namespace Direct300.S7181

def slice : Slice := ⟨24895150517, 24898460954, 83602375017, 83614018965, 11643948⟩

theorem bounds : slice.Valid ∧ slice.pages = 206903 := by decide +kernel

def plan : Schedule 24895150517 24898460954 83602375017 83614018965 :=
  .leaf slice bounds.1

end Direct300.S7181

namespace Direct300.S7182

def slice : Slice := ⟨24898460954, 24901771372, 83614018965, 83625662916, 11643951⟩

theorem bounds : slice.Valid ∧ slice.pages = 206902 := by decide +kernel

def plan : Schedule 24898460954 24901771372 83614018965 83625662916 :=
  .leaf slice bounds.1

end Direct300.S7182

namespace Direct300.S7183

def slice : Slice := ⟨24901771372, 24905081770, 83625662916, 83637306868, 11643952⟩

theorem bounds : slice.Valid ∧ slice.pages = 206900 := by decide +kernel

def plan : Schedule 24901771372 24905081770 83625662916 83637306868 :=
  .leaf slice bounds.1

end Direct300.S7183

namespace Direct300.S7184

def slice : Slice := ⟨24905081770, 24908392147, 83637306868, 83648950813, 11643945⟩

theorem bounds : slice.Valid ∧ slice.pages = 206899 := by decide +kernel

def plan : Schedule 24905081770 24908392147 83637306868 83648950813 :=
  .leaf slice bounds.1

end Direct300.S7184

namespace Direct300.S7185

def slice : Slice := ⟨24908392147, 24911702505, 83648950813, 83660594764, 11643951⟩

theorem bounds : slice.Valid ∧ slice.pages = 206898 := by decide +kernel

def plan : Schedule 24908392147 24911702505 83648950813 83660594764 :=
  .leaf slice bounds.1

end Direct300.S7185

namespace Direct300.S7186

def slice : Slice := ⟨24911702505, 24915012843, 83660594764, 83672238714, 11643950⟩

theorem bounds : slice.Valid ∧ slice.pages = 206897 := by decide +kernel

def plan : Schedule 24911702505 24915012843 83660594764 83672238714 :=
  .leaf slice bounds.1

end Direct300.S7186

namespace Direct300.S7187

def slice : Slice := ⟨24915012843, 24918323161, 83672238714, 83683882663, 11643949⟩

theorem bounds : slice.Valid ∧ slice.pages = 206895 := by decide +kernel

def plan : Schedule 24915012843 24918323161 83672238714 83683882663 :=
  .leaf slice bounds.1

end Direct300.S7187

namespace Direct300.S7188

def slice : Slice := ⟨24918323161, 24921633459, 83683882663, 83695526612, 11643949⟩

theorem bounds : slice.Valid ∧ slice.pages = 206894 := by decide +kernel

def plan : Schedule 24918323161 24921633459 83683882663 83695526612 :=
  .leaf slice bounds.1

end Direct300.S7188

namespace Direct300.S7189

def slice : Slice := ⟨24921633459, 24924943737, 83695526612, 83707170561, 11643949⟩

theorem bounds : slice.Valid ∧ slice.pages = 206893 := by decide +kernel

def plan : Schedule 24921633459 24924943737 83695526612 83707170561 :=
  .leaf slice bounds.1

end Direct300.S7189

namespace Direct300.S7190

def slice : Slice := ⟨24924943737, 24928253995, 83707170561, 83718814510, 11643949⟩

theorem bounds : slice.Valid ∧ slice.pages = 206892 := by decide +kernel

def plan : Schedule 24924943737 24928253995 83707170561 83718814510 :=
  .leaf slice bounds.1

end Direct300.S7190

namespace Direct300.S7191

def slice : Slice := ⟨24928253995, 24931564234, 83718814510, 83730458461, 11643951⟩

theorem bounds : slice.Valid ∧ slice.pages = 206890 := by decide +kernel

def plan : Schedule 24928253995 24931564234 83718814510 83730458461 :=
  .leaf slice bounds.1

end Direct300.S7191

namespace Direct300.S7192

def slice : Slice := ⟨24931564234, 24934874452, 83730458461, 83742102409, 11643948⟩

theorem bounds : slice.Valid ∧ slice.pages = 206889 := by decide +kernel

def plan : Schedule 24931564234 24934874452 83730458461 83742102409 :=
  .leaf slice bounds.1

end Direct300.S7192

namespace Direct300.S7193

def slice : Slice := ⟨24934874452, 24938184651, 83742102409, 83753746360, 11643951⟩

theorem bounds : slice.Valid ∧ slice.pages = 206888 := by decide +kernel

def plan : Schedule 24934874452 24938184651 83742102409 83753746360 :=
  .leaf slice bounds.1

end Direct300.S7193

namespace Direct300.S7194

def slice : Slice := ⟨24938184651, 24941494830, 83753746360, 83765390309, 11643949⟩

theorem bounds : slice.Valid ∧ slice.pages = 206887 := by decide +kernel

def plan : Schedule 24938184651 24941494830 83753746360 83765390309 :=
  .leaf slice bounds.1

end Direct300.S7194

namespace Direct300.S7195

def slice : Slice := ⟨24941494830, 24944804989, 83765390309, 83777034259, 11643950⟩

theorem bounds : slice.Valid ∧ slice.pages = 206885 := by decide +kernel

def plan : Schedule 24941494830 24944804989 83765390309 83777034259 :=
  .leaf slice bounds.1

end Direct300.S7195

namespace Direct300.S7196

def slice : Slice := ⟨24944804989, 24948115128, 83777034259, 83788678208, 11643949⟩

theorem bounds : slice.Valid ∧ slice.pages = 206884 := by decide +kernel

def plan : Schedule 24944804989 24948115128 83777034259 83788678208 :=
  .leaf slice bounds.1

end Direct300.S7196

namespace Direct300.S7197

def slice : Slice := ⟨24948115128, 24951425247, 83788678208, 83800322158, 11643950⟩

theorem bounds : slice.Valid ∧ slice.pages = 206883 := by decide +kernel

def plan : Schedule 24948115128 24951425247 83788678208 83800322158 :=
  .leaf slice bounds.1

end Direct300.S7197

namespace Direct300.S7198

def slice : Slice := ⟨24951425247, 24954735346, 83800322158, 83811966106, 11643948⟩

theorem bounds : slice.Valid ∧ slice.pages = 206882 := by decide +kernel

def plan : Schedule 24951425247 24954735346 83800322158 83811966106 :=
  .leaf slice bounds.1

end Direct300.S7198

namespace Direct300.S7199

def slice : Slice := ⟨24954735346, 24958045425, 83811966106, 83823610055, 11643949⟩

theorem bounds : slice.Valid ∧ slice.pages = 206880 := by decide +kernel

def plan : Schedule 24954735346 24958045425 83811966106 83823610055 :=
  .leaf slice bounds.1

end Direct300.S7199

namespace Direct300.S7200

def slice : Slice := ⟨24958045425, 24961355485, 83823610055, 83835254005, 11643950⟩

theorem bounds : slice.Valid ∧ slice.pages = 206879 := by decide +kernel

def plan : Schedule 24958045425 24961355485 83823610055 83835254005 :=
  .leaf slice bounds.1

end Direct300.S7200

namespace Direct300.G72

def b19 : Schedule 24630250727 24961355485 82670859063 83835254005 :=
  (.join
    (.join
      (.join
        (.join
          (.join
            (.join
              S7101.plan
              (.join S7102.plan S7103.plan))
            (.join
              S7104.plan
              (.join S7105.plan S7106.plan)))
          (.join
            (.join
              S7107.plan
              (.join S7108.plan S7109.plan))
            (.join
              S7110.plan
              (.join S7111.plan S7112.plan))))
        (.join
          (.join
            (.join
              S7113.plan
              (.join S7114.plan S7115.plan))
            (.join
              S7116.plan
              (.join S7117.plan S7118.plan)))
          (.join
            (.join
              S7119.plan
              (.join S7120.plan S7121.plan))
            (.join
              (.join S7122.plan S7123.plan)
              (.join S7124.plan S7125.plan)))))
      (.join
        (.join
          (.join
            (.join
              S7126.plan
              (.join S7127.plan S7128.plan))
            (.join
              S7129.plan
              (.join S7130.plan S7131.plan)))
          (.join
            (.join
              S7132.plan
              (.join S7133.plan S7134.plan))
            (.join
              S7135.plan
              (.join S7136.plan S7137.plan))))
        (.join
          (.join
            (.join
              S7138.plan
              (.join S7139.plan S7140.plan))
            (.join
              S7141.plan
              (.join S7142.plan S7143.plan)))
          (.join
            (.join
              S7144.plan
              (.join S7145.plan S7146.plan))
            (.join
              (.join S7147.plan S7148.plan)
              (.join S7149.plan S7150.plan))))))
    (.join
      (.join
        (.join
          (.join
            (.join
              S7151.plan
              (.join S7152.plan S7153.plan))
            (.join
              S7154.plan
              (.join S7155.plan S7156.plan)))
          (.join
            (.join
              S7157.plan
              (.join S7158.plan S7159.plan))
            (.join
              S7160.plan
              (.join S7161.plan S7162.plan))))
        (.join
          (.join
            (.join
              S7163.plan
              (.join S7164.plan S7165.plan))
            (.join
              S7166.plan
              (.join S7167.plan S7168.plan)))
          (.join
            (.join
              S7169.plan
              (.join S7170.plan S7171.plan))
            (.join
              (.join S7172.plan S7173.plan)
              (.join S7174.plan S7175.plan)))))
      (.join
        (.join
          (.join
            (.join
              S7176.plan
              (.join S7177.plan S7178.plan))
            (.join
              S7179.plan
              (.join S7180.plan S7181.plan)))
          (.join
            (.join
              S7182.plan
              (.join S7183.plan S7184.plan))
            (.join
              S7185.plan
              (.join S7186.plan S7187.plan))))
        (.join
          (.join
            (.join
              S7188.plan
              (.join S7189.plan S7190.plan))
            (.join
              S7191.plan
              (.join S7192.plan S7193.plan)))
          (.join
            (.join
              S7194.plan
              (.join S7195.plan S7196.plan))
            (.join
              (.join S7197.plan S7198.plan)
              (.join S7199.plan S7200.plan)))))))

end Direct300.G72
