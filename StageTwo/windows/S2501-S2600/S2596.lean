import Direct300.Schedule

namespace Direct300.S2596

def slice : Slice := ⟨9430692401, 9434155219, 30212985451, 30224630460, 11645009⟩

theorem bounds : slice.Valid ∧ slice.pages = 216427 := by decide +kernel

def plan : Schedule 9430692401 9434155219 30212985451 30224630460 :=
  .leaf slice bounds.1

end Direct300.S2596
