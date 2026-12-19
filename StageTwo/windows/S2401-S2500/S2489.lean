import Direct300.Schedule

namespace Direct300.S2489

def slice : Slice := ⟨9059817931, 9063287335, 28966969442, 28978614451, 11645009⟩

theorem bounds : slice.Valid ∧ slice.pages = 216838 := by decide +kernel

def plan : Schedule 9059817931 9063287335 28966969442 28978614451 :=
  .leaf slice bounds.1

end Direct300.S2489
