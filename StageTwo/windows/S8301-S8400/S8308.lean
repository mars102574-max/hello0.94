import Direct300.Schedule

namespace Direct300.S8308

def slice : Slice := ⟨28614038999, 28617328713, 96725105999, 96736749946, 11643947⟩

theorem bounds : slice.Valid ∧ slice.pages = 205608 := by decide +kernel

def plan : Schedule 28614038999 28617328713 96725105999 96736749946 :=
  .leaf slice bounds.1

end Direct300.S8308
