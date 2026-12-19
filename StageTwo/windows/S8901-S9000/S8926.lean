import Direct300.Schedule

namespace Direct300.S8926

def slice : Slice := ⟨30643924251, 30647203859, 103921066730, 103932710680, 11643950⟩

theorem bounds : slice.Valid ∧ slice.pages = 204976 := by decide +kernel

def plan : Schedule 30643924251 30647203859 103921066730 103932710680 :=
  .leaf slice bounds.1

end Direct300.S8926
