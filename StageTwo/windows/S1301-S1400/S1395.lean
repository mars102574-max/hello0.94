import Direct300.Schedule

namespace Direct300.S1395

def slice : Slice := ⟨5218614752, 5222177314, 16227329126, 16238974138, 11645012⟩

theorem bounds : slice.Valid ∧ slice.pages = 222661 := by decide +kernel

def plan : Schedule 5218614752 5222177314 16227329126 16238974138 :=
  .leaf slice bounds.1

end Direct300.S1395
