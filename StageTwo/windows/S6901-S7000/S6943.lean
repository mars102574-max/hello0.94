import Direct300.Schedule

namespace Direct300.S6943

def slice : Slice := ⟨24106693018, 24110008282, 80831115061, 80842759006, 11643945⟩

theorem bounds : slice.Valid ∧ slice.pages = 207204 := by decide +kernel

def plan : Schedule 24106693018 24110008282 80831115061 80842759006 :=
  .leaf slice bounds.1

end Direct300.S6943
