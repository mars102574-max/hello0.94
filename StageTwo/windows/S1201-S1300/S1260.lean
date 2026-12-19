import Direct300.Schedule

namespace Direct300.S1260

def slice : Slice := ⟨4736541794, 4740121242, 14655252853, 14666897864, 11645011⟩

theorem bounds : slice.Valid ∧ slice.pages = 223716 := by decide +kernel

def plan : Schedule 4736541794 4740121242 14655252853 14666897864 :=
  .leaf slice bounds.1

end Direct300.S1260
