import Direct300.Schedule

namespace Direct300.S0054

def slice : Slice := ⟨237383485, 241593158, 621391807, 633087241, 11695434⟩

theorem bounds : slice.Valid ∧ slice.pages = 263105 := by decide +kernel

def plan : Schedule 237383485 241593158 621391807 633087241 :=
  .leaf slice bounds.1

end Direct300.S0054
