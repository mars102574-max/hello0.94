import Direct300.Schedule

namespace Direct300.S0800

def slice : Slice := ⟨3075252460, 3078905040, 9303686203, 9315318173, 11631970⟩

theorem bounds : slice.Valid ∧ slice.pages = 228287 := by decide +kernel

def plan : Schedule 3075252460 3078905040 9303686203 9315318173 :=
  .leaf slice bounds.1

end Direct300.S0800
