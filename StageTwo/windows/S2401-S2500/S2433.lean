import Direct300.Schedule

namespace Direct300.S2433

def slice : Slice := ⟨8865429938, 8868902914, 28314848913, 28326493926, 11645013⟩

theorem bounds : slice.Valid ∧ slice.pages = 217061 := by decide +kernel

def plan : Schedule 8865429938 8868902914 28314848913 28326493926 :=
  .leaf slice bounds.1

end Direct300.S2433
