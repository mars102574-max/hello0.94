import Direct300.Schedule

namespace Direct300.S1542

def slice : Slice := ⟨5741087004, 5744633097, 17939145512, 17950790524, 11645012⟩

theorem bounds : slice.Valid ∧ slice.pages = 221631 := by decide +kernel

def plan : Schedule 5741087004 5744633097 17939145512 17950790524 :=
  .leaf slice bounds.1

end Direct300.S1542
