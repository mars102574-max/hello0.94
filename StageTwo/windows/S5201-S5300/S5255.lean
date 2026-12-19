import Direct300.Schedule

namespace Direct300.S5255

def slice : Slice := ⟨18478098941, 18481454637, 61176128460, 61187772412, 11643952⟩

theorem bounds : slice.Valid ∧ slice.pages = 209731 := by decide +kernel

def plan : Schedule 18478098941 18481454637 61176128460 61187772412 :=
  .leaf slice bounds.1

end Direct300.S5255
