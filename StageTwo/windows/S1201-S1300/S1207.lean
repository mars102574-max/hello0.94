import Direct300.Schedule

namespace Direct300.S1207

def slice : Slice := ⟨4546638785, 4550225410, 14038067354, 14049712366, 11645012⟩

theorem bounds : slice.Valid ∧ slice.pages = 224165 := by decide +kernel

def plan : Schedule 4546638785 4550225410 14038067354 14049712366 :=
  .leaf slice bounds.1

end Direct300.S1207
