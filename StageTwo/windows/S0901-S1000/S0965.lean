import Direct300.Schedule

namespace Direct300.S0965

def slice : Slice := ⟨3675194846, 3678815199, 11222961190, 11234593161, 11631971⟩

theorem bounds : slice.Valid ∧ slice.pages = 226273 := by decide +kernel

def plan : Schedule 3675194846 3678815199 11222961190 11234593161 :=
  .leaf slice bounds.1

end Direct300.S0965
