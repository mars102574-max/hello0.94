import Direct300.Schedule

namespace Direct300.S0842

def slice : Slice := ⟨3228477681, 3232121412, 9792228927, 9803860897, 11631970⟩

theorem bounds : slice.Valid ∧ slice.pages = 227734 := by decide +kernel

def plan : Schedule 3228477681 3232121412 9792228927 9803860897 :=
  .leaf slice bounds.1

end Direct300.S0842
