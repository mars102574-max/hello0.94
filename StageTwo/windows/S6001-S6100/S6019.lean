import Direct300.Schedule

namespace Direct300.S6019

def slice : Slice := ⟨21034102400, 21037438273, 70072105808, 70083749755, 11643947⟩

theorem bounds : slice.Valid ∧ slice.pages = 208493 := by decide +kernel

def plan : Schedule 21034102400 21037438273 70072105808 70083749755 :=
  .leaf slice bounds.1

end Direct300.S6019
