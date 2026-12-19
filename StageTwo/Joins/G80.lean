import Direct300.Schedule

namespace Direct300.S7901

def slice : Slice := ⟨27273687573, 27276984399, 91986018589, 91997662539, 11643950⟩

theorem bounds : slice.Valid ∧ slice.pages = 206052 := by decide +kernel

def plan : Schedule 27273687573 27276984399 91986018589 91997662539 :=
  .leaf slice bounds.1

end Direct300.S7901

namespace Direct300.S7902

def slice : Slice := ⟨27276984399, 27280281207, 91997662539, 92009306487, 11643948⟩

theorem bounds : slice.Valid ∧ slice.pages = 206051 := by decide +kernel

def plan : Schedule 27276984399 27280281207 91997662539 92009306487 :=
  .leaf slice bounds.1

end Direct300.S7902

namespace Direct300.S7903

def slice : Slice := ⟨27280281207, 27283577997, 92009306487, 92020950437, 11643950⟩

theorem bounds : slice.Valid ∧ slice.pages = 206050 := by decide +kernel

def plan : Schedule 27280281207 27283577997 92009306487 92020950437 :=
  .leaf slice bounds.1

end Direct300.S7903

namespace Direct300.S7904

def slice : Slice := ⟨27283577997, 27286874769, 92020950437, 92032594385, 11643948⟩

theorem bounds : slice.Valid ∧ slice.pages = 206049 := by decide +kernel

def plan : Schedule 27283577997 27286874769 92020950437 92032594385 :=
  .leaf slice bounds.1

end Direct300.S7904

namespace Direct300.S7905

def slice : Slice := ⟨27286874769, 27290171524, 92032594385, 92044238338, 11643953⟩

theorem bounds : slice.Valid ∧ slice.pages = 206048 := by decide +kernel

def plan : Schedule 27286874769 27290171524 92032594385 92044238338 :=
  .leaf slice bounds.1

end Direct300.S7905

namespace Direct300.S7906

def slice : Slice := ⟨27290171524, 27293468260, 92044238338, 92055882287, 11643949⟩

theorem bounds : slice.Valid ∧ slice.pages = 206046 := by decide +kernel

def plan : Schedule 27290171524 27293468260 92044238338 92055882287 :=
  .leaf slice bounds.1

end Direct300.S7906

namespace Direct300.S7907

def slice : Slice := ⟨27293468260, 27296764978, 92055882287, 92067526234, 11643947⟩

theorem bounds : slice.Valid ∧ slice.pages = 206045 := by decide +kernel

def plan : Schedule 27293468260 27296764978 92055882287 92067526234 :=
  .leaf slice bounds.1

end Direct300.S7907

namespace Direct300.S7908

def slice : Slice := ⟨27296764978, 27300061679, 92067526234, 92079170185, 11643951⟩

theorem bounds : slice.Valid ∧ slice.pages = 206044 := by decide +kernel

def plan : Schedule 27296764978 27300061679 92067526234 92079170185 :=
  .leaf slice bounds.1

end Direct300.S7908

namespace Direct300.S7909

def slice : Slice := ⟨27300061679, 27303358361, 92079170185, 92090814133, 11643948⟩

theorem bounds : slice.Valid ∧ slice.pages = 206043 := by decide +kernel

def plan : Schedule 27300061679 27303358361 92079170185 92090814133 :=
  .leaf slice bounds.1

end Direct300.S7909

namespace Direct300.S7910

def slice : Slice := ⟨27303358361, 27306655026, 92090814133, 92102458085, 11643952⟩

theorem bounds : slice.Valid ∧ slice.pages = 206042 := by decide +kernel

def plan : Schedule 27303358361 27306655026 92090814133 92102458085 :=
  .leaf slice bounds.1

end Direct300.S7910

namespace Direct300.S7911

def slice : Slice := ⟨27306655026, 27309951672, 92102458085, 92114102031, 11643946⟩

theorem bounds : slice.Valid ∧ slice.pages = 206041 := by decide +kernel

def plan : Schedule 27306655026 27309951672 92102458085 92114102031 :=
  .leaf slice bounds.1

end Direct300.S7911

namespace Direct300.S7912

def slice : Slice := ⟨27309951672, 27313248301, 92114102031, 92125745982, 11643951⟩

theorem bounds : slice.Valid ∧ slice.pages = 206040 := by decide +kernel

def plan : Schedule 27309951672 27313248301 92114102031 92125745982 :=
  .leaf slice bounds.1

end Direct300.S7912

namespace Direct300.S7913

def slice : Slice := ⟨27313248301, 27316544912, 92125745982, 92137389933, 11643951⟩

theorem bounds : slice.Valid ∧ slice.pages = 206039 := by decide +kernel

def plan : Schedule 27313248301 27316544912 92125745982 92137389933 :=
  .leaf slice bounds.1

end Direct300.S7913

namespace Direct300.S7914

def slice : Slice := ⟨27316544912, 27319841504, 92137389933, 92149033879, 11643946⟩

theorem bounds : slice.Valid ∧ slice.pages = 206037 := by decide +kernel

def plan : Schedule 27316544912 27319841504 92137389933 92149033879 :=
  .leaf slice bounds.1

end Direct300.S7914

namespace Direct300.S7915

def slice : Slice := ⟨27319841504, 27323138079, 92149033879, 92160677829, 11643950⟩

theorem bounds : slice.Valid ∧ slice.pages = 206036 := by decide +kernel

def plan : Schedule 27319841504 27323138079 92149033879 92160677829 :=
  .leaf slice bounds.1

end Direct300.S7915

namespace Direct300.S7916

def slice : Slice := ⟨27323138079, 27326434636, 92160677829, 92172321778, 11643949⟩

theorem bounds : slice.Valid ∧ slice.pages = 206035 := by decide +kernel

def plan : Schedule 27323138079 27326434636 92160677829 92172321778 :=
  .leaf slice bounds.1

end Direct300.S7916

namespace Direct300.S7917

def slice : Slice := ⟨27326434636, 27329731175, 92172321778, 92183965729, 11643951⟩

theorem bounds : slice.Valid ∧ slice.pages = 206034 := by decide +kernel

def plan : Schedule 27326434636 27329731175 92172321778 92183965729 :=
  .leaf slice bounds.1

end Direct300.S7917

namespace Direct300.S7918

def slice : Slice := ⟨27329731175, 27333027696, 92183965729, 92195609677, 11643948⟩

theorem bounds : slice.Valid ∧ slice.pages = 206033 := by decide +kernel

def plan : Schedule 27329731175 27333027696 92183965729 92195609677 :=
  .leaf slice bounds.1

end Direct300.S7918

namespace Direct300.S7919

def slice : Slice := ⟨27333027696, 27336324200, 92195609677, 92207253630, 11643953⟩

theorem bounds : slice.Valid ∧ slice.pages = 206032 := by decide +kernel

def plan : Schedule 27333027696 27336324200 92195609677 92207253630 :=
  .leaf slice bounds.1

end Direct300.S7919

namespace Direct300.S7920

def slice : Slice := ⟨27336324200, 27339620685, 92207253630, 92218897578, 11643948⟩

theorem bounds : slice.Valid ∧ slice.pages = 206031 := by decide +kernel

def plan : Schedule 27336324200 27339620685 92207253630 92218897578 :=
  .leaf slice bounds.1

end Direct300.S7920

namespace Direct300.S7921

def slice : Slice := ⟨27339620685, 27342917152, 92218897578, 92230541526, 11643948⟩

theorem bounds : slice.Valid ∧ slice.pages = 206030 := by decide +kernel

def plan : Schedule 27339620685 27342917152 92218897578 92230541526 :=
  .leaf slice bounds.1

end Direct300.S7921

namespace Direct300.S7922

def slice : Slice := ⟨27342917152, 27346213602, 92230541526, 92242185477, 11643951⟩

theorem bounds : slice.Valid ∧ slice.pages = 206029 := by decide +kernel

def plan : Schedule 27342917152 27346213602 92230541526 92242185477 :=
  .leaf slice bounds.1

end Direct300.S7922

namespace Direct300.S7923

def slice : Slice := ⟨27346213602, 27349510033, 92242185477, 92253829424, 11643947⟩

theorem bounds : slice.Valid ∧ slice.pages = 206027 := by decide +kernel

def plan : Schedule 27346213602 27349510033 92242185477 92253829424 :=
  .leaf slice bounds.1

end Direct300.S7923

namespace Direct300.S7924

def slice : Slice := ⟨27349510033, 27352806447, 92253829424, 92265473375, 11643951⟩

theorem bounds : slice.Valid ∧ slice.pages = 206026 := by decide +kernel

def plan : Schedule 27349510033 27352806447 92253829424 92265473375 :=
  .leaf slice bounds.1

end Direct300.S7924

namespace Direct300.S7925

def slice : Slice := ⟨27352806447, 27356102843, 92265473375, 92277117325, 11643950⟩

theorem bounds : slice.Valid ∧ slice.pages = 206025 := by decide +kernel

def plan : Schedule 27352806447 27356102843 92265473375 92277117325 :=
  .leaf slice bounds.1

end Direct300.S7925

namespace Direct300.S7926

def slice : Slice := ⟨27356102843, 27359399221, 92277117325, 92288761275, 11643950⟩

theorem bounds : slice.Valid ∧ slice.pages = 206024 := by decide +kernel

def plan : Schedule 27356102843 27359399221 92277117325 92288761275 :=
  .leaf slice bounds.1

end Direct300.S7926

namespace Direct300.S7927

def slice : Slice := ⟨27359399221, 27362695581, 92288761275, 92300405224, 11643949⟩

theorem bounds : slice.Valid ∧ slice.pages = 206023 := by decide +kernel

def plan : Schedule 27359399221 27362695581 92288761275 92300405224 :=
  .leaf slice bounds.1

end Direct300.S7927

namespace Direct300.S7928

def slice : Slice := ⟨27362695581, 27365991923, 92300405224, 92312049174, 11643950⟩

theorem bounds : slice.Valid ∧ slice.pages = 206022 := by decide +kernel

def plan : Schedule 27362695581 27365991923 92300405224 92312049174 :=
  .leaf slice bounds.1

end Direct300.S7928

namespace Direct300.S7929

def slice : Slice := ⟨27365991923, 27369288247, 92312049174, 92323693121, 11643947⟩

theorem bounds : slice.Valid ∧ slice.pages = 206021 := by decide +kernel

def plan : Schedule 27365991923 27369288247 92312049174 92323693121 :=
  .leaf slice bounds.1

end Direct300.S7929

namespace Direct300.S7930

def slice : Slice := ⟨27369288247, 27372584553, 92323693121, 92335337070, 11643949⟩

theorem bounds : slice.Valid ∧ slice.pages = 206020 := by decide +kernel

def plan : Schedule 27369288247 27372584553 92323693121 92335337070 :=
  .leaf slice bounds.1

end Direct300.S7930

namespace Direct300.S7931

def slice : Slice := ⟨27372584553, 27375880842, 92335337070, 92346981021, 11643951⟩

theorem bounds : slice.Valid ∧ slice.pages = 206019 := by decide +kernel

def plan : Schedule 27372584553 27375880842 92335337070 92346981021 :=
  .leaf slice bounds.1

end Direct300.S7931

namespace Direct300.S7932

def slice : Slice := ⟨27375880842, 27379177112, 92346981021, 92358624970, 11643949⟩

theorem bounds : slice.Valid ∧ slice.pages = 206017 := by decide +kernel

def plan : Schedule 27375880842 27379177112 92346981021 92358624970 :=
  .leaf slice bounds.1

end Direct300.S7932

namespace Direct300.S7933

def slice : Slice := ⟨27379177112, 27382473365, 92358624970, 92370268920, 11643950⟩

theorem bounds : slice.Valid ∧ slice.pages = 206016 := by decide +kernel

def plan : Schedule 27379177112 27382473365 92358624970 92370268920 :=
  .leaf slice bounds.1

end Direct300.S7933

namespace Direct300.S7934

def slice : Slice := ⟨27382473365, 27385769600, 92370268920, 92381912870, 11643950⟩

theorem bounds : slice.Valid ∧ slice.pages = 206015 := by decide +kernel

def plan : Schedule 27382473365 27385769600 92370268920 92381912870 :=
  .leaf slice bounds.1

end Direct300.S7934

namespace Direct300.S7935

def slice : Slice := ⟨27385769600, 27389065817, 92381912870, 92393556820, 11643950⟩

theorem bounds : slice.Valid ∧ slice.pages = 206014 := by decide +kernel

def plan : Schedule 27385769600 27389065817 92381912870 92393556820 :=
  .leaf slice bounds.1

end Direct300.S7935

namespace Direct300.S7936

def slice : Slice := ⟨27389065817, 27392362016, 92393556820, 92405200769, 11643949⟩

theorem bounds : slice.Valid ∧ slice.pages = 206013 := by decide +kernel

def plan : Schedule 27389065817 27392362016 92393556820 92405200769 :=
  .leaf slice bounds.1

end Direct300.S7936

namespace Direct300.S7937

def slice : Slice := ⟨27392362016, 27395658197, 92405200769, 92416844718, 11643949⟩

theorem bounds : slice.Valid ∧ slice.pages = 206012 := by decide +kernel

def plan : Schedule 27392362016 27395658197 92405200769 92416844718 :=
  .leaf slice bounds.1

end Direct300.S7937

namespace Direct300.S7938

def slice : Slice := ⟨27395658197, 27398954360, 92416844718, 92428488667, 11643949⟩

theorem bounds : slice.Valid ∧ slice.pages = 206011 := by decide +kernel

def plan : Schedule 27395658197 27398954360 92416844718 92428488667 :=
  .leaf slice bounds.1

end Direct300.S7938

namespace Direct300.S7939

def slice : Slice := ⟨27398954360, 27402250506, 92428488667, 92440132617, 11643950⟩

theorem bounds : slice.Valid ∧ slice.pages = 206010 := by decide +kernel

def plan : Schedule 27398954360 27402250506 92428488667 92440132617 :=
  .leaf slice bounds.1

end Direct300.S7939

namespace Direct300.S7940

def slice : Slice := ⟨27402250506, 27405546633, 92440132617, 92451776565, 11643948⟩

theorem bounds : slice.Valid ∧ slice.pages = 206008 := by decide +kernel

def plan : Schedule 27402250506 27405546633 92440132617 92451776565 :=
  .leaf slice bounds.1

end Direct300.S7940

namespace Direct300.S7941

def slice : Slice := ⟨27405546633, 27408842743, 92451776565, 92463420515, 11643950⟩

theorem bounds : slice.Valid ∧ slice.pages = 206007 := by decide +kernel

def plan : Schedule 27405546633 27408842743 92451776565 92463420515 :=
  .leaf slice bounds.1

end Direct300.S7941

namespace Direct300.S7942

def slice : Slice := ⟨27408842743, 27412138835, 92463420515, 92475064465, 11643950⟩

theorem bounds : slice.Valid ∧ slice.pages = 206006 := by decide +kernel

def plan : Schedule 27408842743 27412138835 92463420515 92475064465 :=
  .leaf slice bounds.1

end Direct300.S7942

namespace Direct300.S7943

def slice : Slice := ⟨27412138835, 27415434909, 92475064465, 92486708415, 11643950⟩

theorem bounds : slice.Valid ∧ slice.pages = 206005 := by decide +kernel

def plan : Schedule 27412138835 27415434909 92475064465 92486708415 :=
  .leaf slice bounds.1

end Direct300.S7943

namespace Direct300.S7944

def slice : Slice := ⟨27415434909, 27418730965, 92486708415, 92498352364, 11643949⟩

theorem bounds : slice.Valid ∧ slice.pages = 206004 := by decide +kernel

def plan : Schedule 27415434909 27418730965 92486708415 92498352364 :=
  .leaf slice bounds.1

end Direct300.S7944

namespace Direct300.S7945

def slice : Slice := ⟨27418730965, 27422027003, 92498352364, 92509996311, 11643947⟩

theorem bounds : slice.Valid ∧ slice.pages = 206003 := by decide +kernel

def plan : Schedule 27418730965 27422027003 92498352364 92509996311 :=
  .leaf slice bounds.1

end Direct300.S7945

namespace Direct300.S7946

def slice : Slice := ⟨27422027003, 27425323024, 92509996311, 92521640262, 11643951⟩

theorem bounds : slice.Valid ∧ slice.pages = 206002 := by decide +kernel

def plan : Schedule 27422027003 27425323024 92509996311 92521640262 :=
  .leaf slice bounds.1

end Direct300.S7946

namespace Direct300.S7947

def slice : Slice := ⟨27425323024, 27428619026, 92521640262, 92533284210, 11643948⟩

theorem bounds : slice.Valid ∧ slice.pages = 206001 := by decide +kernel

def plan : Schedule 27425323024 27428619026 92521640262 92533284210 :=
  .leaf slice bounds.1

end Direct300.S7947

namespace Direct300.S7948

def slice : Slice := ⟨27428619026, 27431915011, 92533284210, 92544928161, 11643951⟩

theorem bounds : slice.Valid ∧ slice.pages = 206000 := by decide +kernel

def plan : Schedule 27428619026 27431915011 92533284210 92544928161 :=
  .leaf slice bounds.1

end Direct300.S7948

namespace Direct300.S7949

def slice : Slice := ⟨27431915011, 27435210978, 92544928161, 92556572110, 11643949⟩

theorem bounds : slice.Valid ∧ slice.pages = 205998 := by decide +kernel

def plan : Schedule 27431915011 27435210978 92544928161 92556572110 :=
  .leaf slice bounds.1

end Direct300.S7949

namespace Direct300.S7950

def slice : Slice := ⟨27435210978, 27438506927, 92556572110, 92568216060, 11643950⟩

theorem bounds : slice.Valid ∧ slice.pages = 205997 := by decide +kernel

def plan : Schedule 27435210978 27438506927 92556572110 92568216060 :=
  .leaf slice bounds.1

end Direct300.S7950

namespace Direct300.S7951

def slice : Slice := ⟨27438506927, 27441802858, 92568216060, 92579860008, 11643948⟩

theorem bounds : slice.Valid ∧ slice.pages = 205996 := by decide +kernel

def plan : Schedule 27438506927 27441802858 92568216060 92579860008 :=
  .leaf slice bounds.1

end Direct300.S7951

namespace Direct300.S7952

def slice : Slice := ⟨27441802858, 27445098772, 92579860008, 92591503959, 11643951⟩

theorem bounds : slice.Valid ∧ slice.pages = 205995 := by decide +kernel

def plan : Schedule 27441802858 27445098772 92579860008 92591503959 :=
  .leaf slice bounds.1

end Direct300.S7952

namespace Direct300.S7953

def slice : Slice := ⟨27445098772, 27448394667, 92591503959, 92603147907, 11643948⟩

theorem bounds : slice.Valid ∧ slice.pages = 205994 := by decide +kernel

def plan : Schedule 27445098772 27448394667 92591503959 92603147907 :=
  .leaf slice bounds.1

end Direct300.S7953

namespace Direct300.S7954

def slice : Slice := ⟨27448394667, 27451690545, 92603147907, 92614791857, 11643950⟩

theorem bounds : slice.Valid ∧ slice.pages = 205993 := by decide +kernel

def plan : Schedule 27448394667 27451690545 92603147907 92614791857 :=
  .leaf slice bounds.1

end Direct300.S7954

namespace Direct300.S7955

def slice : Slice := ⟨27451690545, 27454986405, 92614791857, 92626435807, 11643950⟩

theorem bounds : slice.Valid ∧ slice.pages = 205992 := by decide +kernel

def plan : Schedule 27451690545 27454986405 92614791857 92626435807 :=
  .leaf slice bounds.1

end Direct300.S7955

namespace Direct300.S7956

def slice : Slice := ⟨27454986405, 27458282247, 92626435807, 92638079756, 11643949⟩

theorem bounds : slice.Valid ∧ slice.pages = 205991 := by decide +kernel

def plan : Schedule 27454986405 27458282247 92626435807 92638079756 :=
  .leaf slice bounds.1

end Direct300.S7956

namespace Direct300.S7957

def slice : Slice := ⟨27458282247, 27461578071, 92638079756, 92649723703, 11643947⟩

theorem bounds : slice.Valid ∧ slice.pages = 205989 := by decide +kernel

def plan : Schedule 27458282247 27461578071 92638079756 92649723703 :=
  .leaf slice bounds.1

end Direct300.S7957

namespace Direct300.S7958

def slice : Slice := ⟨27461578071, 27464873878, 92649723703, 92661367655, 11643952⟩

theorem bounds : slice.Valid ∧ slice.pages = 205988 := by decide +kernel

def plan : Schedule 27461578071 27464873878 92649723703 92661367655 :=
  .leaf slice bounds.1

end Direct300.S7958

namespace Direct300.S7959

def slice : Slice := ⟨27464873878, 27468169666, 92661367655, 92673011602, 11643947⟩

theorem bounds : slice.Valid ∧ slice.pages = 205987 := by decide +kernel

def plan : Schedule 27464873878 27468169666 92661367655 92673011602 :=
  .leaf slice bounds.1

end Direct300.S7959

namespace Direct300.S7960

def slice : Slice := ⟨27468169666, 27471465437, 92673011602, 92684655553, 11643951⟩

theorem bounds : slice.Valid ∧ slice.pages = 205986 := by decide +kernel

def plan : Schedule 27468169666 27471465437 92673011602 92684655553 :=
  .leaf slice bounds.1

end Direct300.S7960

namespace Direct300.S7961

def slice : Slice := ⟨27471465437, 27474761190, 92684655553, 92696299502, 11643949⟩

theorem bounds : slice.Valid ∧ slice.pages = 205985 := by decide +kernel

def plan : Schedule 27471465437 27474761190 92684655553 92696299502 :=
  .leaf slice bounds.1

end Direct300.S7961

namespace Direct300.S7962

def slice : Slice := ⟨27474761190, 27478056926, 92696299502, 92707943454, 11643952⟩

theorem bounds : slice.Valid ∧ slice.pages = 205984 := by decide +kernel

def plan : Schedule 27474761190 27478056926 92696299502 92707943454 :=
  .leaf slice bounds.1

end Direct300.S7962

namespace Direct300.S7963

def slice : Slice := ⟨27478056926, 27481352643, 92707943454, 92719587402, 11643948⟩

theorem bounds : slice.Valid ∧ slice.pages = 205983 := by decide +kernel

def plan : Schedule 27478056926 27481352643 92707943454 92719587402 :=
  .leaf slice bounds.1

end Direct300.S7963

namespace Direct300.S7964

def slice : Slice := ⟨27481352643, 27484648343, 92719587402, 92731231352, 11643950⟩

theorem bounds : slice.Valid ∧ slice.pages = 205982 := by decide +kernel

def plan : Schedule 27481352643 27484648343 92719587402 92731231352 :=
  .leaf slice bounds.1

end Direct300.S7964

namespace Direct300.S7965

def slice : Slice := ⟨27484648343, 27487944024, 92731231352, 92742875299, 11643947⟩

theorem bounds : slice.Valid ∧ slice.pages = 205981 := by decide +kernel

def plan : Schedule 27484648343 27487944024 92731231352 92742875299 :=
  .leaf slice bounds.1

end Direct300.S7965

namespace Direct300.S7966

def slice : Slice := ⟨27487944024, 27491239688, 92742875299, 92754519249, 11643950⟩

theorem bounds : slice.Valid ∧ slice.pages = 205979 := by decide +kernel

def plan : Schedule 27487944024 27491239688 92742875299 92754519249 :=
  .leaf slice bounds.1

end Direct300.S7966

namespace Direct300.S7967

def slice : Slice := ⟨27491239688, 27494535335, 92754519249, 92766163200, 11643951⟩

theorem bounds : slice.Valid ∧ slice.pages = 205978 := by decide +kernel

def plan : Schedule 27491239688 27494535335 92754519249 92766163200 :=
  .leaf slice bounds.1

end Direct300.S7967

namespace Direct300.S7968

def slice : Slice := ⟨27494535335, 27497830963, 92766163200, 92777807149, 11643949⟩

theorem bounds : slice.Valid ∧ slice.pages = 205977 := by decide +kernel

def plan : Schedule 27494535335 27497830963 92766163200 92777807149 :=
  .leaf slice bounds.1

end Direct300.S7968

namespace Direct300.S7969

def slice : Slice := ⟨27497830963, 27501126574, 92777807149, 92789451100, 11643951⟩

theorem bounds : slice.Valid ∧ slice.pages = 205976 := by decide +kernel

def plan : Schedule 27497830963 27501126574 92777807149 92789451100 :=
  .leaf slice bounds.1

end Direct300.S7969

namespace Direct300.S7970

def slice : Slice := ⟨27501126574, 27504422166, 92789451100, 92801095046, 11643946⟩

theorem bounds : slice.Valid ∧ slice.pages = 205975 := by decide +kernel

def plan : Schedule 27501126574 27504422166 92789451100 92801095046 :=
  .leaf slice bounds.1

end Direct300.S7970

namespace Direct300.S7971

def slice : Slice := ⟨27504422166, 27507717741, 92801095046, 92812738995, 11643949⟩

theorem bounds : slice.Valid ∧ slice.pages = 205974 := by decide +kernel

def plan : Schedule 27504422166 27507717741 92801095046 92812738995 :=
  .leaf slice bounds.1

end Direct300.S7971

namespace Direct300.S7972

def slice : Slice := ⟨27507717741, 27511013299, 92812738995, 92824382947, 11643952⟩

theorem bounds : slice.Valid ∧ slice.pages = 205973 := by decide +kernel

def plan : Schedule 27507717741 27511013299 92812738995 92824382947 :=
  .leaf slice bounds.1

end Direct300.S7972

namespace Direct300.S7973

def slice : Slice := ⟨27511013299, 27514308838, 92824382947, 92836026894, 11643947⟩

theorem bounds : slice.Valid ∧ slice.pages = 205972 := by decide +kernel

def plan : Schedule 27511013299 27514308838 92824382947 92836026894 :=
  .leaf slice bounds.1

end Direct300.S7973

namespace Direct300.S7974

def slice : Slice := ⟨27514308838, 27517604360, 92836026894, 92847670846, 11643952⟩

theorem bounds : slice.Valid ∧ slice.pages = 205971 := by decide +kernel

def plan : Schedule 27514308838 27517604360 92836026894 92847670846 :=
  .leaf slice bounds.1

end Direct300.S7974

namespace Direct300.S7975

def slice : Slice := ⟨27517604360, 27520899864, 92847670846, 92859314795, 11643949⟩

theorem bounds : slice.Valid ∧ slice.pages = 205969 := by decide +kernel

def plan : Schedule 27517604360 27520899864 92847670846 92859314795 :=
  .leaf slice bounds.1

end Direct300.S7975

namespace Direct300.S7976

def slice : Slice := ⟨27520899864, 27524195350, 92859314795, 92870958745, 11643950⟩

theorem bounds : slice.Valid ∧ slice.pages = 205968 := by decide +kernel

def plan : Schedule 27520899864 27524195350 92859314795 92870958745 :=
  .leaf slice bounds.1

end Direct300.S7976

namespace Direct300.S7977

def slice : Slice := ⟨27524195350, 27527490818, 92870958745, 92882602693, 11643948⟩

theorem bounds : slice.Valid ∧ slice.pages = 205967 := by decide +kernel

def plan : Schedule 27524195350 27527490818 92870958745 92882602693 :=
  .leaf slice bounds.1

end Direct300.S7977

namespace Direct300.S7978

def slice : Slice := ⟨27527490818, 27530786269, 92882602693, 92894246643, 11643950⟩

theorem bounds : slice.Valid ∧ slice.pages = 205966 := by decide +kernel

def plan : Schedule 27527490818 27530786269 92882602693 92894246643 :=
  .leaf slice bounds.1

end Direct300.S7978

namespace Direct300.S7979

def slice : Slice := ⟨27530786269, 27534081702, 92894246643, 92905890593, 11643950⟩

theorem bounds : slice.Valid ∧ slice.pages = 205965 := by decide +kernel

def plan : Schedule 27530786269 27534081702 92894246643 92905890593 :=
  .leaf slice bounds.1

end Direct300.S7979

namespace Direct300.S7980

def slice : Slice := ⟨27534081702, 27537377117, 92905890593, 92917534543, 11643950⟩

theorem bounds : slice.Valid ∧ slice.pages = 205964 := by decide +kernel

def plan : Schedule 27534081702 27537377117 92905890593 92917534543 :=
  .leaf slice bounds.1

end Direct300.S7980

namespace Direct300.S7981

def slice : Slice := ⟨27537377117, 27540672514, 92917534543, 92929178491, 11643948⟩

theorem bounds : slice.Valid ∧ slice.pages = 205963 := by decide +kernel

def plan : Schedule 27537377117 27540672514 92917534543 92929178491 :=
  .leaf slice bounds.1

end Direct300.S7981

namespace Direct300.S7982

def slice : Slice := ⟨27540672514, 27543967894, 92929178491, 92940822442, 11643951⟩

theorem bounds : slice.Valid ∧ slice.pages = 205962 := by decide +kernel

def plan : Schedule 27540672514 27543967894 92929178491 92940822442 :=
  .leaf slice bounds.1

end Direct300.S7982

namespace Direct300.S7983

def slice : Slice := ⟨27543967894, 27547263255, 92940822442, 92952466389, 11643947⟩

theorem bounds : slice.Valid ∧ slice.pages = 205961 := by decide +kernel

def plan : Schedule 27543967894 27547263255 92940822442 92952466389 :=
  .leaf slice bounds.1

end Direct300.S7983

namespace Direct300.S7984

def slice : Slice := ⟨27547263255, 27550558599, 92952466389, 92964110338, 11643949⟩

theorem bounds : slice.Valid ∧ slice.pages = 205959 := by decide +kernel

def plan : Schedule 27547263255 27550558599 92952466389 92964110338 :=
  .leaf slice bounds.1

end Direct300.S7984

namespace Direct300.S7985

def slice : Slice := ⟨27550558599, 27553853926, 92964110338, 92975754290, 11643952⟩

theorem bounds : slice.Valid ∧ slice.pages = 205958 := by decide +kernel

def plan : Schedule 27550558599 27553853926 92964110338 92975754290 :=
  .leaf slice bounds.1

end Direct300.S7985

namespace Direct300.S7986

def slice : Slice := ⟨27553853926, 27557149234, 92975754290, 92987398238, 11643948⟩

theorem bounds : slice.Valid ∧ slice.pages = 205957 := by decide +kernel

def plan : Schedule 27553853926 27557149234 92975754290 92987398238 :=
  .leaf slice bounds.1

end Direct300.S7986

namespace Direct300.S7987

def slice : Slice := ⟨27557149234, 27560444525, 92987398238, 92999042187, 11643949⟩

theorem bounds : slice.Valid ∧ slice.pages = 205956 := by decide +kernel

def plan : Schedule 27557149234 27560444525 92987398238 92999042187 :=
  .leaf slice bounds.1

end Direct300.S7987

namespace Direct300.S7988

def slice : Slice := ⟨27560444525, 27563739798, 92999042187, 93010686137, 11643950⟩

theorem bounds : slice.Valid ∧ slice.pages = 205955 := by decide +kernel

def plan : Schedule 27560444525 27563739798 92999042187 93010686137 :=
  .leaf slice bounds.1

end Direct300.S7988

namespace Direct300.S7989

def slice : Slice := ⟨27563739798, 27567035053, 93010686137, 93022330085, 11643948⟩

theorem bounds : slice.Valid ∧ slice.pages = 205954 := by decide +kernel

def plan : Schedule 27563739798 27567035053 93010686137 93022330085 :=
  .leaf slice bounds.1

end Direct300.S7989

namespace Direct300.S7990

def slice : Slice := ⟨27567035053, 27570330291, 93022330085, 93033974036, 11643951⟩

theorem bounds : slice.Valid ∧ slice.pages = 205953 := by decide +kernel

def plan : Schedule 27567035053 27570330291 93022330085 93033974036 :=
  .leaf slice bounds.1

end Direct300.S7990

namespace Direct300.S7991

def slice : Slice := ⟨27570330291, 27573625511, 93033974036, 93045617987, 11643951⟩

theorem bounds : slice.Valid ∧ slice.pages = 205952 := by decide +kernel

def plan : Schedule 27570330291 27573625511 93033974036 93045617987 :=
  .leaf slice bounds.1

end Direct300.S7991

namespace Direct300.S7992

def slice : Slice := ⟨27573625511, 27576920713, 93045617987, 93057261936, 11643949⟩

theorem bounds : slice.Valid ∧ slice.pages = 205951 := by decide +kernel

def plan : Schedule 27573625511 27576920713 93045617987 93057261936 :=
  .leaf slice bounds.1

end Direct300.S7992

namespace Direct300.S7993

def slice : Slice := ⟨27576920713, 27580215897, 93057261936, 93068905884, 11643948⟩

theorem bounds : slice.Valid ∧ slice.pages = 205949 := by decide +kernel

def plan : Schedule 27576920713 27580215897 93057261936 93068905884 :=
  .leaf slice bounds.1

end Direct300.S7993

namespace Direct300.S7994

def slice : Slice := ⟨27580215897, 27583511064, 93068905884, 93080549836, 11643952⟩

theorem bounds : slice.Valid ∧ slice.pages = 205948 := by decide +kernel

def plan : Schedule 27580215897 27583511064 93068905884 93080549836 :=
  .leaf slice bounds.1

end Direct300.S7994

namespace Direct300.S7995

def slice : Slice := ⟨27583511064, 27586806212, 93080549836, 93092193781, 11643945⟩

theorem bounds : slice.Valid ∧ slice.pages = 205947 := by decide +kernel

def plan : Schedule 27583511064 27586806212 93080549836 93092193781 :=
  .leaf slice bounds.1

end Direct300.S7995

namespace Direct300.S7996

def slice : Slice := ⟨27586806212, 27590101344, 93092193781, 93103837733, 11643952⟩

theorem bounds : slice.Valid ∧ slice.pages = 205946 := by decide +kernel

def plan : Schedule 27586806212 27590101344 93092193781 93103837733 :=
  .leaf slice bounds.1

end Direct300.S7996

namespace Direct300.S7997

def slice : Slice := ⟨27590101344, 27593396457, 93103837733, 93115481683, 11643950⟩

theorem bounds : slice.Valid ∧ slice.pages = 205945 := by decide +kernel

def plan : Schedule 27590101344 27593396457 93103837733 93115481683 :=
  .leaf slice bounds.1

end Direct300.S7997

namespace Direct300.S7998

def slice : Slice := ⟨27593396457, 27596691553, 93115481683, 93127125632, 11643949⟩

theorem bounds : slice.Valid ∧ slice.pages = 205944 := by decide +kernel

def plan : Schedule 27593396457 27596691553 93115481683 93127125632 :=
  .leaf slice bounds.1

end Direct300.S7998

namespace Direct300.S7999

def slice : Slice := ⟨27596691553, 27599986631, 93127125632, 93138769582, 11643950⟩

theorem bounds : slice.Valid ∧ slice.pages = 205943 := by decide +kernel

def plan : Schedule 27596691553 27599986631 93127125632 93138769582 :=
  .leaf slice bounds.1

end Direct300.S7999

namespace Direct300.S8000

def slice : Slice := ⟨27599986631, 27603281691, 93138769582, 93150413530, 11643948⟩

theorem bounds : slice.Valid ∧ slice.pages = 205942 := by decide +kernel

def plan : Schedule 27599986631 27603281691 93138769582 93150413530 :=
  .leaf slice bounds.1

end Direct300.S8000

namespace Direct300.G80

def b19 : Schedule 27273687573 27603281691 91986018589 93150413530 :=
  (.join
    (.join
      (.join
        (.join
          (.join
            (.join
              S7901.plan
              (.join S7902.plan S7903.plan))
            (.join
              S7904.plan
              (.join S7905.plan S7906.plan)))
          (.join
            (.join
              S7907.plan
              (.join S7908.plan S7909.plan))
            (.join
              S7910.plan
              (.join S7911.plan S7912.plan))))
        (.join
          (.join
            (.join
              S7913.plan
              (.join S7914.plan S7915.plan))
            (.join
              S7916.plan
              (.join S7917.plan S7918.plan)))
          (.join
            (.join
              S7919.plan
              (.join S7920.plan S7921.plan))
            (.join
              (.join S7922.plan S7923.plan)
              (.join S7924.plan S7925.plan)))))
      (.join
        (.join
          (.join
            (.join
              S7926.plan
              (.join S7927.plan S7928.plan))
            (.join
              S7929.plan
              (.join S7930.plan S7931.plan)))
          (.join
            (.join
              S7932.plan
              (.join S7933.plan S7934.plan))
            (.join
              S7935.plan
              (.join S7936.plan S7937.plan))))
        (.join
          (.join
            (.join
              S7938.plan
              (.join S7939.plan S7940.plan))
            (.join
              S7941.plan
              (.join S7942.plan S7943.plan)))
          (.join
            (.join
              S7944.plan
              (.join S7945.plan S7946.plan))
            (.join
              (.join S7947.plan S7948.plan)
              (.join S7949.plan S7950.plan))))))
    (.join
      (.join
        (.join
          (.join
            (.join
              S7951.plan
              (.join S7952.plan S7953.plan))
            (.join
              S7954.plan
              (.join S7955.plan S7956.plan)))
          (.join
            (.join
              S7957.plan
              (.join S7958.plan S7959.plan))
            (.join
              S7960.plan
              (.join S7961.plan S7962.plan))))
        (.join
          (.join
            (.join
              S7963.plan
              (.join S7964.plan S7965.plan))
            (.join
              S7966.plan
              (.join S7967.plan S7968.plan)))
          (.join
            (.join
              S7969.plan
              (.join S7970.plan S7971.plan))
            (.join
              (.join S7972.plan S7973.plan)
              (.join S7974.plan S7975.plan)))))
      (.join
        (.join
          (.join
            (.join
              S7976.plan
              (.join S7977.plan S7978.plan))
            (.join
              S7979.plan
              (.join S7980.plan S7981.plan)))
          (.join
            (.join
              S7982.plan
              (.join S7983.plan S7984.plan))
            (.join
              S7985.plan
              (.join S7986.plan S7987.plan))))
        (.join
          (.join
            (.join
              S7988.plan
              (.join S7989.plan S7990.plan))
            (.join
              S7991.plan
              (.join S7992.plan S7993.plan)))
          (.join
            (.join
              S7994.plan
              (.join S7995.plan S7996.plan))
            (.join
              (.join S7997.plan S7998.plan)
              (.join S7999.plan S8000.plan)))))))

end Direct300.G80
