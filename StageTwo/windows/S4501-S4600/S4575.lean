import Direct300.Schedule

namespace Direct300.S4575

def slice : Slice := ⟨16189429147, 16192805317, 53258242864, 53269886815, 11643951⟩

theorem bounds : slice.Valid ∧ slice.pages = 211011 := by decide +kernel

def plan : Schedule 16189429147 16192805317 53258242864 53269886815 :=
  .leaf slice bounds.1

end Direct300.S4575
