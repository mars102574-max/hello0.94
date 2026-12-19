import Direct300.Schedule

namespace Direct300.S0491

def slice : Slice := ⟨1934372276, 1938111420, 5709407590, 5721039560, 11631970⟩

theorem bounds : slice.Valid ∧ slice.pages = 233697 := by decide +kernel

def plan : Schedule 1934372276 1938111420 5709407590 5721039560 :=
  .leaf slice bounds.1

end Direct300.S0491
