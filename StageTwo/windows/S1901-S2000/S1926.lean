import Direct300.Schedule

namespace Direct300.S1926

def slice : Slice := ⟨7095608533, 7099118600, 22410829136, 22422474143, 11645007⟩

theorem bounds : slice.Valid ∧ slice.pages = 219380 := by decide +kernel

def plan : Schedule 7095608533 7099118600 22410829136 22422474143 :=
  .leaf slice bounds.1

end Direct300.S1926
