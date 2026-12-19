import Direct300.Schedule

namespace Direct300.S6562

def slice : Slice := ⟨22842042945, 22845366324, 76394770335, 76406414283, 11643948⟩

theorem bounds : slice.Valid ∧ slice.pages = 207712 := by decide +kernel

def plan : Schedule 22842042945 22845366324 76394770335 76406414283 :=
  .leaf slice bounds.1

end Direct300.S6562
