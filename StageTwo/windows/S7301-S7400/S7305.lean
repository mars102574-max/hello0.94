import Direct300.Schedule

namespace Direct300.S7305

def slice : Slice := ⟨25305493804, 25308801794, 85046224743, 85057868691, 11643948⟩

theorem bounds : slice.Valid ∧ slice.pages = 206750 := by decide +kernel

def plan : Schedule 25305493804 25308801794 85046224743 85057868691 :=
  .leaf slice bounds.1

end Direct300.S7305
