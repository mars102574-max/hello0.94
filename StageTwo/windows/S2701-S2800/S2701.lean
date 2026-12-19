import Direct300.Schedule

namespace Direct300.S2701

def slice : Slice := ⟨9793964459, 9797421095, 31435711440, 31447356451, 11645011⟩

theorem bounds : slice.Valid ∧ slice.pages = 216040 := by decide +kernel

def plan : Schedule 9793964459 9797421095 31435711440 31447356451 :=
  .leaf slice bounds.1

end Direct300.S2701
