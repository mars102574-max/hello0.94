import Direct300.Schedule

namespace Direct300.S0986

def slice : Slice := ⟨3751185452, 3754802140, 11467232552, 11478864522, 11631970⟩

theorem bounds : slice.Valid ∧ slice.pages = 226043 := by decide +kernel

def plan : Schedule 3751185452 3754802140 11467232552 11478864522 :=
  .leaf slice bounds.1

end Direct300.S0986
