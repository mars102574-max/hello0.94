import Direct300.Schedule

namespace Direct300.S5334

def slice : Slice := ⟨18743113228, 18746466734, 62096000463, 62107644415, 11643952⟩

theorem bounds : slice.Valid ∧ slice.pages = 209595 := by decide +kernel

def plan : Schedule 18743113228 18746466734 62096000463 62107644415 :=
  .leaf slice bounds.1

end Direct300.S5334
