import Direct300.Schedule

namespace Direct300.S1927

def slice : Slice := ⟨7099118600, 7102628584, 22422474143, 22434119151, 11645008⟩

theorem bounds : slice.Valid ∧ slice.pages = 219374 := by decide +kernel

def plan : Schedule 7099118600 7102628584 22422474143 22434119151 :=
  .leaf slice bounds.1

end Direct300.S1927
