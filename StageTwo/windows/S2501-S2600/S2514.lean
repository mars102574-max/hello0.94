import Direct300.Schedule

namespace Direct300.S2514

def slice : Slice := ⟨9146534205, 9150002043, 29258094680, 29269739688, 11645008⟩

theorem bounds : slice.Valid ∧ slice.pages = 216740 := by decide +kernel

def plan : Schedule 9146534205 9150002043 29258094680 29269739688 :=
  .leaf slice bounds.1

end Direct300.S2514
