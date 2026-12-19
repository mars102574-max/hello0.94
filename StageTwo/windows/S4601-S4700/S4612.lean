import Direct300.Schedule

namespace Direct300.S4612

def slice : Slice := ⟨16314325844, 16317700817, 53689068992, 53700712942, 11643950⟩

theorem bounds : slice.Valid ∧ slice.pages = 210936 := by decide +kernel

def plan : Schedule 16314325844 16317700817 53689068992 53700712942 :=
  .leaf slice bounds.1

end Direct300.S4612
