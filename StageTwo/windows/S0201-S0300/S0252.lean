import Direct300.Schedule

namespace Direct300.S0252

def slice : Slice := ⟨1026123832, 1029997536, 2925122354, 2936782618, 11660264⟩

theorem bounds : slice.Valid ∧ slice.pages = 242107 := by decide +kernel

def plan : Schedule 1026123832 1029997536 2925122354 2936782618 :=
  .leaf slice bounds.1

end Direct300.S0252
