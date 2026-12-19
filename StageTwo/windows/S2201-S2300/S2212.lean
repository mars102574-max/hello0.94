import Direct300.Schedule

namespace Direct300.S2212

def slice : Slice := ⟨8096263602, 8099751600, 25741301829, 25752946840, 11645011⟩

theorem bounds : slice.Valid ∧ slice.pages = 218000 := by decide +kernel

def plan : Schedule 8096263602 8099751600 25741301829 25752946840 :=
  .leaf slice bounds.1

end Direct300.S2212
