import Direct300.Schedule

namespace Direct300.S0339

def slice : Slice := ⟨1360558131, 1364375001, 3939565518, 3951225785, 11660267⟩

theorem bounds : slice.Valid ∧ slice.pages = 238555 := by decide +kernel

def plan : Schedule 1360558131 1364375001 3939565518 3951225785 :=
  .leaf slice bounds.1

end Direct300.S0339
