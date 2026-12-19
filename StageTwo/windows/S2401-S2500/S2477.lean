import Direct300.Schedule

namespace Direct300.S2477

def slice : Slice := ⟨9018180160, 9021650322, 28827229330, 28838874339, 11645009⟩

theorem bounds : slice.Valid ∧ slice.pages = 216886 := by decide +kernel

def plan : Schedule 9018180160 9021650322 28827229330 28838874339 :=
  .leaf slice bounds.1

end Direct300.S2477
