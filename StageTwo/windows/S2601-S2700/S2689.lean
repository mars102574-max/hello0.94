import Direct300.Schedule

namespace Direct300.S2689

def slice : Slice := ⟨9752480330, 9755937658, 31295971329, 31307616337, 11645008⟩

theorem bounds : slice.Valid ∧ slice.pages = 216083 := by decide +kernel

def plan : Schedule 9752480330 9755937658 31295971329 31307616337 :=
  .leaf slice bounds.1

end Direct300.S2689
