import Direct300.Schedule

namespace Direct300.S1075

def slice : Slice := ⟨4072416335, 4076018384, 12502477849, 12514109818, 11631969⟩

theorem bounds : slice.Valid ∧ slice.pages = 225129 := by decide +kernel

def plan : Schedule 4072416335 4076018384 12502477849 12514109818 :=
  .leaf slice bounds.1

end Direct300.S1075
