import Direct300.Schedule

namespace Direct300.S1597

def slice : Slice := ⟨5935966485, 5939506852, 18579621031, 18591266042, 11645011⟩

theorem bounds : slice.Valid ∧ slice.pages = 221273 := by decide +kernel

def plan : Schedule 5935966485 5939506852 18579621031 18591266042 :=
  .leaf slice bounds.1

end Direct300.S1597
