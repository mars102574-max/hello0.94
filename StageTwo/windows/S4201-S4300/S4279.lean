import Direct300.Schedule

namespace Direct300.S4279

def slice : Slice := ⟨15188591911, 15191978359, 49811536319, 49823181327, 11645008⟩

theorem bounds : slice.Valid ∧ slice.pages = 211653 := by decide +kernel

def plan : Schedule 15188591911 15191978359 49811536319 49823181327 :=
  .leaf slice bounds.1

end Direct300.S4279
