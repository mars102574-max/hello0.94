import Direct300.Schedule

namespace Direct300.S2432

def slice : Slice := ⟨8861956899, 8865429938, 28303203906, 28314848913, 11645007⟩

theorem bounds : slice.Valid ∧ slice.pages = 217065 := by decide +kernel

def plan : Schedule 8861956899 8865429938 28303203906 28314848913 :=
  .leaf slice bounds.1

end Direct300.S2432
