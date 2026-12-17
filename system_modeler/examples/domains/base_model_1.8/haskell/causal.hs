-- The causal part of a domain model, stated as tables.  Edit the tables, not the shape of this file.
module Domain where

import Spyderisk.Domain.Source

causalTables :: CausalSource
causalTables = CausalSource
  { causalNodes =
      [ ("spaces:Accessible","AssetBehaviourNode")
      , ("spaces:B.C.SBS.8","ThreatNode")
      , ("spaces:B.IS.BnUS.8","ThreatNode")
      , ("spaces:CriminalAccess","AssetBehaviourNode")
      , ("spaces:Criminality","AssetBehaviourNode")
      , ("spaces:E.D.BnS.0","ThreatNode")
      , ("spaces:E.D.SPES.6","ThreatNode")
      , ("spaces:EmergencyExit","AssetControlNode")
      , ("spaces:Fire","AssetBehaviourNode")
      , ("spaces:FireEscape","ControlStrategyNode")
      , ("spaces:FireResistance","AssetTWAttributeNode")
      , ("spaces:FireSprinkers","AssetControlNode")
      , ("spaces:Inaccessible","AssetTWAttributeNode")
      , ("spaces:LawAbiding","AssetTWAttributeNode")
      , ("spaces:LockedDoor","ControlStrategyNode")
      , ("spaces:LossOfFireResistance","AssetBehaviourNode")
      , ("spaces:OccupantTW","AssetTWAttributeNode")
      , ("spaces:PhysicalDanger","AssetBehaviourNode")
      , ("spaces:PhysicalIntrusion","AssetBehaviourNode")
      , ("spaces:PhysicalLock","AssetControlNode")
      , ("spaces:PhysicalSafety","AssetTWAttributeNode")
      , ("spaces:PoliceAccess","AssetTWAttributeNode")
      , ("spaces:Policed","AssetControlNode")
      , ("spaces:PolicedInside","ControlStrategyNode")
      , ("spaces:PolicedOutside","ControlStrategyNode")
      , ("spaces:S.C.SBSmE.3","ThreatNode")
      , ("spaces:S.D.nBPS.0","ThreatNode")
      , ("spaces:S.E.pBPS.9","ThreatNode")
      , ("spaces:S.F.S.1","ThreatNode")
      , ("spaces:S.F.SBS.0","ThreatNode")
      , ("spaces:S.IS.BPSoB.8","ThreatNode")
      , ("spaces:S.P.SBPS.3","ThreatNode")
      , ("spaces:SprinklerSystem","ControlStrategyNode")
      ]
  , causalEdges =
      [ ("causedBy:BCSBS8-accessible","spaces:B.C.SBS.8","spaces:Accessible","CausedByEdge")
      , ("causedBy:BCSBS8-policedInside","spaces:B.C.SBS.8","spaces:PolicedInside","CausedByEdge")
      , ("causedBy:BCSBS8-policedOutside","spaces:B.C.SBS.8","spaces:PolicedOutside","CausedByEdge")
      , ("causedBy:BPSoB8-fireEscape","spaces:S.IS.BPSoB.8","spaces:FireEscape","CausedByEdge")
      , ("causedBy:BPSoB8-inaccessible","spaces:S.IS.BPSoB.8","spaces:Inaccessible","CausedByEdge")
      , ("causedBy:BnS0-fire","spaces:E.D.BnS.0","spaces:Fire","CausedByEdge")
      , ("causedBy:BnUS8-fireEscape","spaces:B.IS.BnUS.8","spaces:FireEscape","CausedByEdge")
      , ("causedBy:FS1-fireRes","spaces:S.F.S.1","spaces:FireResistance","CausedByEdge")
      , ("causedBy:FS1-occupantTW","spaces:S.F.S.1","spaces:OccupantTW","CausedByEdge")
      , ("causedBy:FS1-sprinklerSystem","spaces:S.F.S.1","spaces:SprinklerSystem","CausedByEdge")
      , ("causedBy:FSBS0-fire","spaces:S.F.SBS.0","spaces:Fire","CausedByEdge")
      , ("causedBy:FSBS0-fireRes-boundary","spaces:S.F.SBS.0","spaces:FireResistance","CausedByEdge")
      , ("causedBy:FSBS0-fireRes-inside","spaces:S.F.SBS.0","spaces:FireResistance","CausedByEdge")
      , ("causedBy:SBPS3-inaccessible","spaces:S.P.SBPS.3","spaces:Inaccessible","CausedByEdge")
      , ("causedBy:SBPS3-lockedDoor","spaces:S.P.SBPS.3","spaces:LockedDoor","CausedByEdge")
      , ("causedBy:SBPS3-occupantTW","spaces:S.P.SBPS.3","spaces:OccupantTW","CausedByEdge")
      , ("causedBy:SBSmE3-accessible","spaces:S.C.SBSmE.3","spaces:Accessible","CausedByEdge")
      , ("causedBy:SBSmE3-criminalAccess","spaces:S.C.SBSmE.3","spaces:CriminalAccess","CausedByEdge")
      , ("causedBy:SBSmE3-criminality","spaces:S.C.SBSmE.3","spaces:Criminality","CausedByEdge")
      , ("causedBy:SPES6-fire","spaces:E.D.SPES.6","spaces:Fire","CausedByEdge")
      , ("causedBy:SPES6-fireEscape","spaces:E.D.SPES.6","spaces:FireEscape","CausedByEdge")
      , ("causedBy:nBPS0-fire","spaces:S.D.nBPS.0","spaces:Fire","CausedByEdge")
      , ("causedBy:nBPS0-physDanger","spaces:S.D.nBPS.0","spaces:PhysicalDanger","CausedByEdge")
      , ("hasControl:fireEscape-emergExit","spaces:FireEscape","spaces:EmergencyExit","HasControlEdge")
      , ("hasControl:lockedDoor-physLock","spaces:LockedDoor","spaces:PhysicalLock","HasControlEdge")
      , ("hasControl:policedInside-policed","spaces:PolicedInside","spaces:Policed","HasControlEdge")
      , ("hasControl:policedOutside-policed","spaces:PolicedOutside","spaces:Policed","HasControlEdge")
      , ("hasControl:sprinklerSystem-sprinklers","spaces:SprinklerSystem","spaces:FireSprinkers","HasControlEdge")
      , ("induces:BCSBS8-criminalAccess","spaces:B.C.SBS.8","spaces:CriminalAccess","InducesEdge")
      , ("induces:BPSoB8-accessible","spaces:S.IS.BPSoB.8","spaces:Accessible","InducesEdge")
      , ("induces:BPSoB8-exitAccessible","spaces:S.IS.BPSoB.8","spaces:Accessible","InducesEdge")
      , ("induces:BnS0-physDanger","spaces:E.D.BnS.0","spaces:PhysicalDanger","InducesEdge")
      , ("induces:BnUS8-accessible","spaces:B.IS.BnUS.8","spaces:Accessible","InducesEdge")
      , ("induces:FS1-fire","spaces:S.F.S.1","spaces:Fire","InducesEdge")
      , ("induces:FSBS0-fire","spaces:S.F.SBS.0","spaces:Fire","InducesEdge")
      , ("induces:SBPS3-physIntrusion","spaces:S.P.SBPS.3","spaces:PhysicalIntrusion","InducesEdge")
      , ("induces:SBSmE3-criminality","spaces:S.C.SBSmE.3","spaces:Criminality","InducesEdge")
      , ("induces:SPES6-physDanger","spaces:E.D.SPES.6","spaces:PhysicalDanger","InducesEdge")
      , ("induces:nBPS0-physDanger","spaces:S.D.nBPS.0","spaces:PhysicalDanger","InducesEdge")
      , ("triggeredBy:SPES6-lockedDoor","spaces:E.D.SPES.6","spaces:LockedDoor","TriggeredByEdge")
      , ("undermines:accessible-inaccessible","spaces:Accessible","spaces:Inaccessible","UnderminesEdge")
      , ("undermines:criminalAccess-policeAccess","spaces:CriminalAccess","spaces:PoliceAccess","UnderminesEdge")
      , ("undermines:criminality-lawAbiding","spaces:Criminality","spaces:LawAbiding","UnderminesEdge")
      , ("undermines:lossFireRes-fireRes","spaces:LossOfFireResistance","spaces:FireResistance","UnderminesEdge")
      , ("undermines:physDanger-physSafety","spaces:PhysicalDanger","spaces:PhysicalSafety","UnderminesEdge")
      , ("undermines:physIntrusion-occupantTW","spaces:PhysicalIntrusion","spaces:OccupantTW","UnderminesEdge")
      ]
  , connectors =
      [ ("hasProp:asset-accessible","spaces:Asset","spaces:Accessible","HasPropertyEdge")
      , ("hasProp:asset-fireRes","spaces:Asset","spaces:FireResistance","HasPropertyEdge")
      , ("hasProp:asset-inaccessible","spaces:Asset","spaces:Inaccessible","HasPropertyEdge")
      , ("hasProp:asset-lossFireRes","spaces:Asset","spaces:LossOfFireResistance","HasPropertyEdge")
      , ("hasProp:asset-physDanger","spaces:Asset","spaces:PhysicalDanger","HasPropertyEdge")
      , ("hasProp:asset-physSafety","spaces:Asset","spaces:PhysicalSafety","HasPropertyEdge")
      , ("hasProp:boundary-criminalAccess","spaces:Boundary","spaces:CriminalAccess","HasPropertyEdge")
      , ("hasProp:boundary-policeAccess","spaces:Boundary","spaces:PoliceAccess","HasPropertyEdge")
      , ("hasProp:entrance-emergExit","spaces:Entrance","spaces:EmergencyExit","HasPropertyEdge")
      , ("hasProp:entrance-physLock","spaces:Entrance","spaces:PhysicalLock","HasPropertyEdge")
      , ("hasProp:privateSpace-fireSprinklers","spaces:PrivateSpace","spaces:FireSprinkers","HasPropertyEdge")
      , ("hasProp:space-criminality","spaces:Space","spaces:Criminality","HasPropertyEdge")
      , ("hasProp:space-fire","spaces:Space","spaces:Fire","HasPropertyEdge")
      , ("hasProp:space-lawAbiding","spaces:Space","spaces:LawAbiding","HasPropertyEdge")
      , ("hasProp:space-occupantTW","spaces:Space","spaces:OccupantTW","HasPropertyEdge")
      , ("hasProp:space-physIntrusion","spaces:Space","spaces:PhysicalIntrusion","HasPropertyEdge")
      , ("hasProp:space-policed","spaces:Space","spaces:Policed","HasPropertyEdge")
      , ("involves:BCSBS8-door","spaces:B.C.SBS.8","spaces:Boundary","InvolvesEdge")
      , ("involves:BCSBS8-inside","spaces:B.C.SBS.8","spaces:Space","InvolvesEdge")
      , ("involves:BCSBS8-outside","spaces:B.C.SBS.8","spaces:Space","InvolvesEdge")
      , ("involves:BPSoB8-door","spaces:S.IS.BPSoB.8","spaces:Boundary","InvolvesEdge")
      , ("involves:BPSoB8-exit","spaces:S.IS.BPSoB.8","spaces:Boundary","InvolvesEdge")
      , ("involves:BPSoB8-private_space","spaces:S.IS.BPSoB.8","spaces:PrivateSpace","InvolvesEdge")
      , ("involves:BnS0-adjacent_space","spaces:E.D.BnS.0","spaces:Space","InvolvesEdge")
      , ("involves:BnS0-boundary","spaces:E.D.BnS.0","spaces:Boundary","InvolvesEdge")
      , ("involves:BnUS8-boundary","spaces:B.IS.BnUS.8","spaces:Boundary","InvolvesEdge")
      , ("involves:BnUS8-public_space","spaces:B.IS.BnUS.8","spaces:PublicSpace","InvolvesEdge")
      , ("involves:FS1-space","spaces:S.F.S.1","spaces:Space","InvolvesEdge")
      , ("involves:FSBS0-boundary","spaces:S.F.SBS.0","spaces:Boundary","InvolvesEdge")
      , ("involves:FSBS0-inside","spaces:S.F.SBS.0","spaces:Space","InvolvesEdge")
      , ("involves:FSBS0-outside","spaces:S.F.SBS.0","spaces:Space","InvolvesEdge")
      , ("involves:SBPS3-door","spaces:S.P.SBPS.3","spaces:Boundary","InvolvesEdge")
      , ("involves:SBPS3-inside","spaces:S.P.SBPS.3","spaces:PrivateSpace","InvolvesEdge")
      , ("involves:SBPS3-outside","spaces:S.P.SBPS.3","spaces:Space","InvolvesEdge")
      , ("involves:SBSmE3-door","spaces:S.C.SBSmE.3","spaces:Boundary","InvolvesEdge")
      , ("involves:SBSmE3-exit","spaces:S.C.SBSmE.3","spaces:Entrance","InvolvesEdge")
      , ("involves:SBSmE3-inside","spaces:S.C.SBSmE.3","spaces:Space","InvolvesEdge")
      , ("involves:SBSmE3-outside","spaces:S.C.SBSmE.3","spaces:Space","InvolvesEdge")
      , ("involves:SPES6-door","spaces:E.D.SPES.6","spaces:Entrance","InvolvesEdge")
      , ("involves:SPES6-inside","spaces:E.D.SPES.6","spaces:PrivateSpace","InvolvesEdge")
      , ("involves:SPES6-outside","spaces:E.D.SPES.6","spaces:Space","InvolvesEdge")
      , ("involves:nBPS0-boundary","spaces:S.D.nBPS.0","spaces:Boundary","InvolvesEdge")
      , ("involves:nBPS0-space","spaces:S.D.nBPS.0","spaces:PrivateSpace","InvolvesEdge")
      , ("involves:pBPS9-space","spaces:S.E.pBPS.9","spaces:PrivateSpace","InvolvesEdge")
      ]
  , roles =
      [ ("involves:BPSoB8-exit","NonUniqueRole")
      , ("involves:BnS0-adjacent_space","NonUniqueRole")
      , ("involves:BnUS8-public_space","NonUniqueRole")
      , ("involves:SBSmE3-exit","NonUniqueRole")
      , ("involves:nBPS0-boundary","NonUniqueRole")
      , ("involves:pBPS9-space","UniqueRole")
      ]
  , causalRules =
      [ RuleSource
          { ruleName   = "spaces:Inaccessible"
          , lhs        = Pattern
                [ ("n0","spaces:Asset")
                ]
                []
          , rhs        = Pattern
                [ ("n0","spaces:Asset")
                , ("n1","spaces:Inaccessible")
                ]
                [ ("e0","n0","n1","hasProp:asset-inaccessible")
                ]
          , distinct   = []
          , folds      = []
          , conditions = []
          }
      , RuleSource
          { ruleName   = "spaces:Accessible"
          , lhs        = Pattern
                [ ("n0","spaces:Asset")
                ]
                []
          , rhs        = Pattern
                [ ("n0","spaces:Asset")
                , ("n1","spaces:Accessible")
                ]
                [ ("e0","n0","n1","hasProp:asset-accessible")
                ]
          , distinct   = []
          , folds      = []
          , conditions = []
          }
      , RuleSource
          { ruleName   = "spaces:PhysicalSafety"
          , lhs        = Pattern
                [ ("n0","spaces:Asset")
                ]
                []
          , rhs        = Pattern
                [ ("n0","spaces:Asset")
                , ("n1","spaces:PhysicalSafety")
                ]
                [ ("e0","n0","n1","hasProp:asset-physSafety")
                ]
          , distinct   = []
          , folds      = []
          , conditions = []
          }
      , RuleSource
          { ruleName   = "spaces:PhysicalDanger"
          , lhs        = Pattern
                [ ("n0","spaces:Asset")
                ]
                []
          , rhs        = Pattern
                [ ("n0","spaces:Asset")
                , ("n1","spaces:PhysicalDanger")
                ]
                [ ("e0","n0","n1","hasProp:asset-physDanger")
                ]
          , distinct   = []
          , folds      = []
          , conditions = []
          }
      , RuleSource
          { ruleName   = "spaces:FireResistance"
          , lhs        = Pattern
                [ ("n0","spaces:Asset")
                ]
                []
          , rhs        = Pattern
                [ ("n0","spaces:Asset")
                , ("n1","spaces:FireResistance")
                ]
                [ ("e0","n0","n1","hasProp:asset-fireRes")
                ]
          , distinct   = []
          , folds      = []
          , conditions = []
          }
      , RuleSource
          { ruleName   = "spaces:LossOfFireResistance"
          , lhs        = Pattern
                [ ("n0","spaces:Asset")
                ]
                []
          , rhs        = Pattern
                [ ("n0","spaces:Asset")
                , ("n1","spaces:LossOfFireResistance")
                ]
                [ ("e0","n0","n1","hasProp:asset-lossFireRes")
                ]
          , distinct   = []
          , folds      = []
          , conditions = []
          }
      , RuleSource
          { ruleName   = "spaces:OccupantTW"
          , lhs        = Pattern
                [ ("n0","spaces:Space")
                ]
                []
          , rhs        = Pattern
                [ ("n0","spaces:Space")
                , ("n1","spaces:OccupantTW")
                ]
                [ ("e0","n0","n1","hasProp:space-occupantTW")
                ]
          , distinct   = []
          , folds      = []
          , conditions = []
          }
      , RuleSource
          { ruleName   = "spaces:PhysicalIntrusion"
          , lhs        = Pattern
                [ ("n0","spaces:Space")
                ]
                []
          , rhs        = Pattern
                [ ("n0","spaces:Space")
                , ("n1","spaces:PhysicalIntrusion")
                ]
                [ ("e0","n0","n1","hasProp:space-physIntrusion")
                ]
          , distinct   = []
          , folds      = []
          , conditions = []
          }
      , RuleSource
          { ruleName   = "spaces:Fire"
          , lhs        = Pattern
                [ ("n0","spaces:Space")
                ]
                []
          , rhs        = Pattern
                [ ("n0","spaces:Space")
                , ("n1","spaces:Fire")
                ]
                [ ("e0","n0","n1","hasProp:space-fire")
                ]
          , distinct   = []
          , folds      = []
          , conditions = []
          }
      , RuleSource
          { ruleName   = "spaces:FireSprinkers"
          , lhs        = Pattern
                [ ("n0","spaces:PrivateSpace")
                ]
                []
          , rhs        = Pattern
                [ ("n0","spaces:PrivateSpace")
                , ("n1","spaces:FireSprinkers")
                ]
                [ ("e0","n0","n1","hasProp:privateSpace-fireSprinklers")
                ]
          , distinct   = []
          , folds      = []
          , conditions = []
          }
      , RuleSource
          { ruleName   = "spaces:PhysicalLock"
          , lhs        = Pattern
                [ ("n0","spaces:Entrance")
                ]
                []
          , rhs        = Pattern
                [ ("n0","spaces:Entrance")
                , ("n1","spaces:PhysicalLock")
                ]
                [ ("e0","n0","n1","hasProp:entrance-physLock")
                ]
          , distinct   = []
          , folds      = []
          , conditions = []
          }
      , RuleSource
          { ruleName   = "spaces:EmergencyExit"
          , lhs        = Pattern
                [ ("n0","spaces:Entrance")
                ]
                []
          , rhs        = Pattern
                [ ("n0","spaces:Entrance")
                , ("n1","spaces:EmergencyExit")
                ]
                [ ("e0","n0","n1","hasProp:entrance-emergExit")
                ]
          , distinct   = []
          , folds      = []
          , conditions = []
          }
      , RuleSource
          { ruleName   = "spaces:LawAbiding"
          , lhs        = Pattern
                [ ("n0","spaces:Space")
                ]
                []
          , rhs        = Pattern
                [ ("n0","spaces:Space")
                , ("n1","spaces:LawAbiding")
                ]
                [ ("e0","n0","n1","hasProp:space-lawAbiding")
                ]
          , distinct   = []
          , folds      = []
          , conditions = []
          }
      , RuleSource
          { ruleName   = "spaces:Criminality"
          , lhs        = Pattern
                [ ("n0","spaces:Space")
                ]
                []
          , rhs        = Pattern
                [ ("n0","spaces:Space")
                , ("n1","spaces:Criminality")
                ]
                [ ("e0","n0","n1","hasProp:space-criminality")
                ]
          , distinct   = []
          , folds      = []
          , conditions = []
          }
      , RuleSource
          { ruleName   = "spaces:Policed"
          , lhs        = Pattern
                [ ("n0","spaces:Space")
                ]
                []
          , rhs        = Pattern
                [ ("n0","spaces:Space")
                , ("n1","spaces:Policed")
                ]
                [ ("e0","n0","n1","hasProp:space-policed")
                ]
          , distinct   = []
          , folds      = []
          , conditions = []
          }
      , RuleSource
          { ruleName   = "spaces:PoliceAccess"
          , lhs        = Pattern
                [ ("n0","spaces:Boundary")
                ]
                []
          , rhs        = Pattern
                [ ("n0","spaces:Boundary")
                , ("n1","spaces:PoliceAccess")
                ]
                [ ("e0","n0","n1","hasProp:boundary-policeAccess")
                ]
          , distinct   = []
          , folds      = []
          , conditions = []
          }
      , RuleSource
          { ruleName   = "spaces:CriminalAccess"
          , lhs        = Pattern
                [ ("n0","spaces:Boundary")
                ]
                []
          , rhs        = Pattern
                [ ("n0","spaces:Boundary")
                , ("n1","spaces:CriminalAccess")
                ]
                [ ("e0","n0","n1","hasProp:boundary-criminalAccess")
                ]
          , distinct   = []
          , folds      = []
          , conditions = []
          }
      , RuleSource
          { ruleName   = "spaces:S.P.SBPS.3"
          , lhs        = Pattern
                [ ("p:door","spaces:Boundary")
                , ("p:insPhysIntrusion","spaces:PhysicalIntrusion")
                , ("p:inside","spaces:PrivateSpace")
                , ("p:outInaccessible","spaces:Inaccessible")
                , ("p:outOccupantTW","spaces:OccupantTW")
                , ("p:outside","spaces:Space")
                , ("p:relIn","spaces:with")
                , ("p:relOut","spaces:with")
                ]
                [ ("ep:insPhysIntrusion","p:inside","p:insPhysIntrusion","hasProp:space-physIntrusion")
                , ("ep:outInaccessible","p:outside","p:outInaccessible","hasProp:asset-inaccessible")
                , ("ep:outOccupantTW","p:outside","p:outOccupantTW","hasProp:space-occupantTW")
                , ("ep:relIn-src","p:relIn","p:door","with:src")
                , ("ep:relIn-tgt","p:relIn","p:inside","with:tgt")
                , ("ep:relOut-src","p:relOut","p:door","with:src")
                , ("ep:relOut-tgt","p:relOut","p:outside","with:tgt")
                ]
          , rhs        = Pattern
                [ ("p:door","spaces:Boundary")
                , ("p:insPhysIntrusion","spaces:PhysicalIntrusion")
                , ("p:inside","spaces:PrivateSpace")
                , ("p:outInaccessible","spaces:Inaccessible")
                , ("p:outOccupantTW","spaces:OccupantTW")
                , ("p:outside","spaces:Space")
                , ("p:relIn","spaces:with")
                , ("p:relOut","spaces:with")
                , ("p:threat","spaces:S.P.SBPS.3")
                ]
                [ ("ep:insPhysIntrusion","p:inside","p:insPhysIntrusion","hasProp:space-physIntrusion")
                , ("ep:outInaccessible","p:outside","p:outInaccessible","hasProp:asset-inaccessible")
                , ("ep:outOccupantTW","p:outside","p:outOccupantTW","hasProp:space-occupantTW")
                , ("ep:relIn-src","p:relIn","p:door","with:src")
                , ("ep:relIn-tgt","p:relIn","p:inside","with:tgt")
                , ("ep:relOut-src","p:relOut","p:door","with:src")
                , ("ep:relOut-tgt","p:relOut","p:outside","with:tgt")
                , ("ep:t-cbInaccessible","p:threat","p:outInaccessible","causedBy:SBPS3-inaccessible")
                , ("ep:t-cbOccupantTW","p:threat","p:outOccupantTW","causedBy:SBPS3-occupantTW")
                , ("ep:t-induces","p:threat","p:insPhysIntrusion","induces:SBPS3-physIntrusion")
                , ("ep:t-invDoor","p:threat","p:door","involves:SBPS3-door")
                , ("ep:t-invInside","p:threat","p:inside","involves:SBPS3-inside")
                , ("ep:t-invOutside","p:threat","p:outside","involves:SBPS3-outside")
                ]
          , distinct   = [("p:inside","p:outside"),("p:relIn","p:relOut")]
          , folds      = []
          , conditions = []
          }
      , RuleSource
          { ruleName   = "spaces:LockedDoor"
          , lhs        = Pattern
                [ ("p:door","spaces:Entrance")
                , ("p:physLockProp","spaces:PhysicalLock")
                ]
                [ ("ep:door-physLock","p:door","p:physLockProp","hasProp:entrance-physLock")
                ]
          , rhs        = Pattern
                [ ("p:door","spaces:Entrance")
                , ("p:lockedDoorCS","spaces:LockedDoor")
                , ("p:physLockProp","spaces:PhysicalLock")
                ]
                [ ("ep:door-physLock","p:door","p:physLockProp","hasProp:entrance-physLock")
                , ("ep:lcks-hasCtrl","p:lockedDoorCS","p:physLockProp","hasControl:lockedDoor-physLock")
                ]
          , distinct   = []
          , folds      = []
          , conditions = [CondSource "Forbid" (Pattern
                    [ ("p:door","spaces:Entrance")
                    , ("p:physLockProp","spaces:PhysicalLock")
                    , ("p:shared-cs-absent","spaces:LockedDoor")
                    ]
                    [ ("ep:door-physLock","p:door","p:physLockProp","hasProp:entrance-physLock")
                    , ("ep:shared-hasControl-absent","p:shared-cs-absent","p:physLockProp","hasControl:lockedDoor-physLock")
                    ]), CondSource "Require" (Pattern
                    [ ("p:door","spaces:Entrance")
                    , ("p:insPhysIntrusion","spaces:PhysicalIntrusion")
                    , ("p:inside","spaces:PrivateSpace")
                    , ("p:outInaccessible","spaces:Inaccessible")
                    , ("p:outOccupantTW","spaces:OccupantTW")
                    , ("p:outside","spaces:Space")
                    , ("p:physLockProp","spaces:PhysicalLock")
                    , ("p:relIn","spaces:with")
                    , ("p:relOut","spaces:with")
                    , ("p:threat","spaces:S.P.SBPS.3")
                    ]
                    [ ("ep:door-physLock","p:door","p:physLockProp","hasProp:entrance-physLock")
                    , ("ep:insPhysIntrusion","p:inside","p:insPhysIntrusion","hasProp:space-physIntrusion")
                    , ("ep:outInaccessible","p:outside","p:outInaccessible","hasProp:asset-inaccessible")
                    , ("ep:outOccupantTW","p:outside","p:outOccupantTW","hasProp:space-occupantTW")
                    , ("ep:relIn-src","p:relIn","p:door","with:src")
                    , ("ep:relIn-tgt","p:relIn","p:inside","with:tgt")
                    , ("ep:relOut-src","p:relOut","p:door","with:src")
                    , ("ep:relOut-tgt","p:relOut","p:outside","with:tgt")
                    , ("ep:t-cbInaccessible","p:threat","p:outInaccessible","causedBy:SBPS3-inaccessible")
                    , ("ep:t-cbOccupantTW","p:threat","p:outOccupantTW","causedBy:SBPS3-occupantTW")
                    , ("ep:t-induces","p:threat","p:insPhysIntrusion","induces:SBPS3-physIntrusion")
                    , ("ep:t-invDoor","p:threat","p:door","involves:SBPS3-door")
                    , ("ep:t-invInside","p:threat","p:inside","involves:SBPS3-inside")
                    , ("ep:t-invOutside","p:threat","p:outside","involves:SBPS3-outside")
                    ])]
          }
      , RuleSource
          { ruleName   = "rule"
          , lhs        = Pattern
                [ ("p:door","spaces:Entrance")
                , ("p:insPhysIntrusion","spaces:PhysicalIntrusion")
                , ("p:inside","spaces:PrivateSpace")
                , ("p:lockedDoorCS","spaces:LockedDoor")
                , ("p:outInaccessible","spaces:Inaccessible")
                , ("p:outOccupantTW","spaces:OccupantTW")
                , ("p:outside","spaces:Space")
                , ("p:physLockProp","spaces:PhysicalLock")
                , ("p:relIn","spaces:with")
                , ("p:relOut","spaces:with")
                , ("p:threat","spaces:S.P.SBPS.3")
                ]
                [ ("ep:door-physLock","p:door","p:physLockProp","hasProp:entrance-physLock")
                , ("ep:insPhysIntrusion","p:inside","p:insPhysIntrusion","hasProp:space-physIntrusion")
                , ("ep:lcks-hasCtrl","p:lockedDoorCS","p:physLockProp","hasControl:lockedDoor-physLock")
                , ("ep:outInaccessible","p:outside","p:outInaccessible","hasProp:asset-inaccessible")
                , ("ep:outOccupantTW","p:outside","p:outOccupantTW","hasProp:space-occupantTW")
                , ("ep:relIn-src","p:relIn","p:door","with:src")
                , ("ep:relIn-tgt","p:relIn","p:inside","with:tgt")
                , ("ep:relOut-src","p:relOut","p:door","with:src")
                , ("ep:relOut-tgt","p:relOut","p:outside","with:tgt")
                , ("ep:t-cbInaccessible","p:threat","p:outInaccessible","causedBy:SBPS3-inaccessible")
                , ("ep:t-cbOccupantTW","p:threat","p:outOccupantTW","causedBy:SBPS3-occupantTW")
                , ("ep:t-induces","p:threat","p:insPhysIntrusion","induces:SBPS3-physIntrusion")
                , ("ep:t-invDoor","p:threat","p:door","involves:SBPS3-door")
                , ("ep:t-invInside","p:threat","p:inside","involves:SBPS3-inside")
                , ("ep:t-invOutside","p:threat","p:outside","involves:SBPS3-outside")
                ]
          , rhs        = Pattern
                [ ("p:door","spaces:Entrance")
                , ("p:insPhysIntrusion","spaces:PhysicalIntrusion")
                , ("p:inside","spaces:PrivateSpace")
                , ("p:lockedDoorCS","spaces:LockedDoor")
                , ("p:outInaccessible","spaces:Inaccessible")
                , ("p:outOccupantTW","spaces:OccupantTW")
                , ("p:outside","spaces:Space")
                , ("p:physLockProp","spaces:PhysicalLock")
                , ("p:relIn","spaces:with")
                , ("p:relOut","spaces:with")
                , ("p:threat","spaces:S.P.SBPS.3")
                ]
                [ ("ep:door-physLock","p:door","p:physLockProp","hasProp:entrance-physLock")
                , ("ep:insPhysIntrusion","p:inside","p:insPhysIntrusion","hasProp:space-physIntrusion")
                , ("ep:lcks-hasCtrl","p:lockedDoorCS","p:physLockProp","hasControl:lockedDoor-physLock")
                , ("ep:outInaccessible","p:outside","p:outInaccessible","hasProp:asset-inaccessible")
                , ("ep:outOccupantTW","p:outside","p:outOccupantTW","hasProp:space-occupantTW")
                , ("ep:relIn-src","p:relIn","p:door","with:src")
                , ("ep:relIn-tgt","p:relIn","p:inside","with:tgt")
                , ("ep:relOut-src","p:relOut","p:door","with:src")
                , ("ep:relOut-tgt","p:relOut","p:outside","with:tgt")
                , ("ep:t-cbInaccessible","p:threat","p:outInaccessible","causedBy:SBPS3-inaccessible")
                , ("ep:t-cbLockedDoor","p:threat","p:lockedDoorCS","causedBy:SBPS3-lockedDoor")
                , ("ep:t-cbOccupantTW","p:threat","p:outOccupantTW","causedBy:SBPS3-occupantTW")
                , ("ep:t-induces","p:threat","p:insPhysIntrusion","induces:SBPS3-physIntrusion")
                , ("ep:t-invDoor","p:threat","p:door","involves:SBPS3-door")
                , ("ep:t-invInside","p:threat","p:inside","involves:SBPS3-inside")
                , ("ep:t-invOutside","p:threat","p:outside","involves:SBPS3-outside")
                ]
          , distinct   = [("p:inside","p:outside"),("p:relIn","p:relOut")]
          , folds      = []
          , conditions = []
          }
      , RuleSource
          { ruleName   = "spaces:S.F.S.1"
          , lhs        = Pattern
                [ ("p:fire","spaces:Fire")
                , ("p:fireRes","spaces:FireResistance")
                , ("p:occupantTW","spaces:OccupantTW")
                , ("p:space","spaces:Space")
                ]
                [ ("ep:space-fire","p:space","p:fire","hasProp:space-fire")
                , ("ep:space-fireRes","p:space","p:fireRes","hasProp:asset-fireRes")
                , ("ep:space-occupantTW","p:space","p:occupantTW","hasProp:space-occupantTW")
                ]
          , rhs        = Pattern
                [ ("p:fire","spaces:Fire")
                , ("p:fireRes","spaces:FireResistance")
                , ("p:occupantTW","spaces:OccupantTW")
                , ("p:space","spaces:Space")
                , ("p:threat","spaces:S.F.S.1")
                ]
                [ ("ep:space-fire","p:space","p:fire","hasProp:space-fire")
                , ("ep:space-fireRes","p:space","p:fireRes","hasProp:asset-fireRes")
                , ("ep:space-occupantTW","p:space","p:occupantTW","hasProp:space-occupantTW")
                , ("ep:t-cbFireRes","p:threat","p:fireRes","causedBy:FS1-fireRes")
                , ("ep:t-cbOccTW","p:threat","p:occupantTW","causedBy:FS1-occupantTW")
                , ("ep:t-indFire","p:threat","p:fire","induces:FS1-fire")
                , ("ep:t-invSpace","p:threat","p:space","involves:FS1-space")
                ]
          , distinct   = []
          , folds      = []
          , conditions = []
          }
      , RuleSource
          { ruleName   = "spaces:SprinklerSystem"
          , lhs        = Pattern
                [ ("p:fireSprinklers","spaces:FireSprinkers")
                , ("p:space","spaces:Space")
                ]
                [ ("ep:space-fireSprinks","p:space","p:fireSprinklers","hasProp:privateSpace-fireSprinklers")
                ]
          , rhs        = Pattern
                [ ("p:fireSprinklers","spaces:FireSprinkers")
                , ("p:space","spaces:Space")
                , ("p:sprinklerCS","spaces:SprinklerSystem")
                ]
                [ ("ep:space-fireSprinks","p:space","p:fireSprinklers","hasProp:privateSpace-fireSprinklers")
                , ("ep:sprink-hasCtrl","p:sprinklerCS","p:fireSprinklers","hasControl:sprinklerSystem-sprinklers")
                ]
          , distinct   = []
          , folds      = []
          , conditions = [CondSource "Forbid" (Pattern
                    [ ("p:fireSprinklers","spaces:FireSprinkers")
                    , ("p:shared-cs-absent","spaces:SprinklerSystem")
                    , ("p:space","spaces:Space")
                    ]
                    [ ("ep:shared-hasControl-absent","p:shared-cs-absent","p:fireSprinklers","hasControl:sprinklerSystem-sprinklers")
                    , ("ep:space-fireSprinks","p:space","p:fireSprinklers","hasProp:privateSpace-fireSprinklers")
                    ]), CondSource "Require" (Pattern
                    [ ("p:fire","spaces:Fire")
                    , ("p:fireRes","spaces:FireResistance")
                    , ("p:fireSprinklers","spaces:FireSprinkers")
                    , ("p:occupantTW","spaces:OccupantTW")
                    , ("p:space","spaces:Space")
                    , ("p:threat","spaces:S.F.S.1")
                    ]
                    [ ("ep:space-fire","p:space","p:fire","hasProp:space-fire")
                    , ("ep:space-fireRes","p:space","p:fireRes","hasProp:asset-fireRes")
                    , ("ep:space-fireSprinks","p:space","p:fireSprinklers","hasProp:privateSpace-fireSprinklers")
                    , ("ep:space-occupantTW","p:space","p:occupantTW","hasProp:space-occupantTW")
                    , ("ep:t-cbFireRes","p:threat","p:fireRes","causedBy:FS1-fireRes")
                    , ("ep:t-cbOccTW","p:threat","p:occupantTW","causedBy:FS1-occupantTW")
                    , ("ep:t-indFire","p:threat","p:fire","induces:FS1-fire")
                    , ("ep:t-invSpace","p:threat","p:space","involves:FS1-space")
                    ])]
          }
      , RuleSource
          { ruleName   = "rule #2"
          , lhs        = Pattern
                [ ("p:fire","spaces:Fire")
                , ("p:fireRes","spaces:FireResistance")
                , ("p:fireSprinklers","spaces:FireSprinkers")
                , ("p:occupantTW","spaces:OccupantTW")
                , ("p:space","spaces:Space")
                , ("p:sprinklerCS","spaces:SprinklerSystem")
                , ("p:threat","spaces:S.F.S.1")
                ]
                [ ("ep:space-fire","p:space","p:fire","hasProp:space-fire")
                , ("ep:space-fireRes","p:space","p:fireRes","hasProp:asset-fireRes")
                , ("ep:space-fireSprinks","p:space","p:fireSprinklers","hasProp:privateSpace-fireSprinklers")
                , ("ep:space-occupantTW","p:space","p:occupantTW","hasProp:space-occupantTW")
                , ("ep:sprink-hasCtrl","p:sprinklerCS","p:fireSprinklers","hasControl:sprinklerSystem-sprinklers")
                , ("ep:t-cbFireRes","p:threat","p:fireRes","causedBy:FS1-fireRes")
                , ("ep:t-cbOccTW","p:threat","p:occupantTW","causedBy:FS1-occupantTW")
                , ("ep:t-indFire","p:threat","p:fire","induces:FS1-fire")
                , ("ep:t-invSpace","p:threat","p:space","involves:FS1-space")
                ]
          , rhs        = Pattern
                [ ("p:fire","spaces:Fire")
                , ("p:fireRes","spaces:FireResistance")
                , ("p:fireSprinklers","spaces:FireSprinkers")
                , ("p:occupantTW","spaces:OccupantTW")
                , ("p:space","spaces:Space")
                , ("p:sprinklerCS","spaces:SprinklerSystem")
                , ("p:threat","spaces:S.F.S.1")
                ]
                [ ("ep:space-fire","p:space","p:fire","hasProp:space-fire")
                , ("ep:space-fireRes","p:space","p:fireRes","hasProp:asset-fireRes")
                , ("ep:space-fireSprinks","p:space","p:fireSprinklers","hasProp:privateSpace-fireSprinklers")
                , ("ep:space-occupantTW","p:space","p:occupantTW","hasProp:space-occupantTW")
                , ("ep:sprink-hasCtrl","p:sprinklerCS","p:fireSprinklers","hasControl:sprinklerSystem-sprinklers")
                , ("ep:t-cbFireRes","p:threat","p:fireRes","causedBy:FS1-fireRes")
                , ("ep:t-cbOccTW","p:threat","p:occupantTW","causedBy:FS1-occupantTW")
                , ("ep:t-cbSprinkler","p:threat","p:sprinklerCS","causedBy:FS1-sprinklerSystem")
                , ("ep:t-indFire","p:threat","p:fire","induces:FS1-fire")
                , ("ep:t-invSpace","p:threat","p:space","involves:FS1-space")
                ]
          , distinct   = []
          , folds      = []
          , conditions = []
          }
      , RuleSource
          { ruleName   = "spaces:S.F.SBS.0"
          , lhs        = Pattern
                [ ("p:sf-boundary","spaces:Boundary")
                , ("p:sf-boundaryFireRes","spaces:FireResistance")
                , ("p:sf-inside","spaces:Space")
                , ("p:sf-insideFire","spaces:Fire")
                , ("p:sf-insideFireRes","spaces:FireResistance")
                , ("p:sf-outside","spaces:Space")
                , ("p:sf-outsideFire","spaces:Fire")
                , ("p:sf-relIn","spaces:with")
                , ("p:sf-relOut","spaces:with")
                ]
                [ ("ep:sf-boundaryFireRes","p:sf-boundary","p:sf-boundaryFireRes","hasProp:asset-fireRes")
                , ("ep:sf-insideFire","p:sf-inside","p:sf-insideFire","hasProp:space-fire")
                , ("ep:sf-insideFireRes","p:sf-inside","p:sf-insideFireRes","hasProp:asset-fireRes")
                , ("ep:sf-outsideFire","p:sf-outside","p:sf-outsideFire","hasProp:space-fire")
                , ("ep:sf-relIn-src","p:sf-relIn","p:sf-boundary","with:src")
                , ("ep:sf-relIn-tgt","p:sf-relIn","p:sf-inside","with:tgt")
                , ("ep:sf-relOut-src","p:sf-relOut","p:sf-boundary","with:src")
                , ("ep:sf-relOut-tgt","p:sf-relOut","p:sf-outside","with:tgt")
                ]
          , rhs        = Pattern
                [ ("p:sf-boundary","spaces:Boundary")
                , ("p:sf-boundaryFireRes","spaces:FireResistance")
                , ("p:sf-inside","spaces:Space")
                , ("p:sf-insideFire","spaces:Fire")
                , ("p:sf-insideFireRes","spaces:FireResistance")
                , ("p:sf-outside","spaces:Space")
                , ("p:sf-outsideFire","spaces:Fire")
                , ("p:sf-relIn","spaces:with")
                , ("p:sf-relOut","spaces:with")
                , ("p:threat","spaces:S.F.SBS.0")
                ]
                [ ("ep:sf-boundaryFireRes","p:sf-boundary","p:sf-boundaryFireRes","hasProp:asset-fireRes")
                , ("ep:sf-cbBndFireRes","p:threat","p:sf-boundaryFireRes","causedBy:FSBS0-fireRes-boundary")
                , ("ep:sf-cbInsFireRes","p:threat","p:sf-insideFireRes","causedBy:FSBS0-fireRes-inside")
                , ("ep:sf-cbOutFire","p:threat","p:sf-outsideFire","causedBy:FSBS0-fire")
                , ("ep:sf-indFire","p:threat","p:sf-insideFire","induces:FSBS0-fire")
                , ("ep:sf-insideFire","p:sf-inside","p:sf-insideFire","hasProp:space-fire")
                , ("ep:sf-insideFireRes","p:sf-inside","p:sf-insideFireRes","hasProp:asset-fireRes")
                , ("ep:sf-invBound","p:threat","p:sf-boundary","involves:FSBS0-boundary")
                , ("ep:sf-invIn","p:threat","p:sf-inside","involves:FSBS0-inside")
                , ("ep:sf-invOut","p:threat","p:sf-outside","involves:FSBS0-outside")
                , ("ep:sf-outsideFire","p:sf-outside","p:sf-outsideFire","hasProp:space-fire")
                , ("ep:sf-relIn-src","p:sf-relIn","p:sf-boundary","with:src")
                , ("ep:sf-relIn-tgt","p:sf-relIn","p:sf-inside","with:tgt")
                , ("ep:sf-relOut-src","p:sf-relOut","p:sf-boundary","with:src")
                , ("ep:sf-relOut-tgt","p:sf-relOut","p:sf-outside","with:tgt")
                ]
          , distinct   = [("p:sf-inside","p:sf-outside"),("p:sf-relIn","p:sf-relOut")]
          , folds      = []
          , conditions = []
          }
      , RuleSource
          { ruleName   = "spaces:E.D.SPES.6"
          , lhs        = Pattern
                [ ("p:sp6-door","spaces:Entrance")
                , ("p:sp6-doorPhysDanger","spaces:PhysicalDanger")
                , ("p:sp6-inside","spaces:PrivateSpace")
                , ("p:sp6-insideFire","spaces:Fire")
                , ("p:sp6-lockedDoorCS","spaces:LockedDoor")
                , ("p:sp6-outside","spaces:Space")
                , ("p:sp6-physLock","spaces:PhysicalLock")
                , ("p:sp6-relIn","spaces:to")
                , ("p:sp6-relOut","spaces:from")
                ]
                [ ("ep:sp6-door-physLock","p:sp6-door","p:sp6-physLock","hasProp:entrance-physLock")
                , ("ep:sp6-doorPhysDanger","p:sp6-door","p:sp6-doorPhysDanger","hasProp:asset-physDanger")
                , ("ep:sp6-insideFire","p:sp6-inside","p:sp6-insideFire","hasProp:space-fire")
                , ("ep:sp6-lcks-hasCtrl","p:sp6-lockedDoorCS","p:sp6-physLock","hasControl:lockedDoor-physLock")
                , ("ep:sp6-relIn-src","p:sp6-relIn","p:sp6-door","to:src")
                , ("ep:sp6-relIn-tgt","p:sp6-relIn","p:sp6-inside","to:tgt")
                , ("ep:sp6-relOut-src","p:sp6-relOut","p:sp6-door","from:src")
                , ("ep:sp6-relOut-tgt","p:sp6-relOut","p:sp6-outside","from:tgt")
                ]
          , rhs        = Pattern
                [ ("p:sp6-door","spaces:Entrance")
                , ("p:sp6-doorPhysDanger","spaces:PhysicalDanger")
                , ("p:sp6-inside","spaces:PrivateSpace")
                , ("p:sp6-insideFire","spaces:Fire")
                , ("p:sp6-lockedDoorCS","spaces:LockedDoor")
                , ("p:sp6-outside","spaces:Space")
                , ("p:sp6-physLock","spaces:PhysicalLock")
                , ("p:sp6-relIn","spaces:to")
                , ("p:sp6-relOut","spaces:from")
                , ("p:threat","spaces:E.D.SPES.6")
                ]
                [ ("ep:sp6-cbFire","p:threat","p:sp6-insideFire","causedBy:SPES6-fire")
                , ("ep:sp6-door-physLock","p:sp6-door","p:sp6-physLock","hasProp:entrance-physLock")
                , ("ep:sp6-doorPhysDanger","p:sp6-door","p:sp6-doorPhysDanger","hasProp:asset-physDanger")
                , ("ep:sp6-indPhysDanger","p:threat","p:sp6-doorPhysDanger","induces:SPES6-physDanger")
                , ("ep:sp6-insideFire","p:sp6-inside","p:sp6-insideFire","hasProp:space-fire")
                , ("ep:sp6-invDoor","p:threat","p:sp6-door","involves:SPES6-door")
                , ("ep:sp6-invIn","p:threat","p:sp6-inside","involves:SPES6-inside")
                , ("ep:sp6-invOut","p:threat","p:sp6-outside","involves:SPES6-outside")
                , ("ep:sp6-lcks-hasCtrl","p:sp6-lockedDoorCS","p:sp6-physLock","hasControl:lockedDoor-physLock")
                , ("ep:sp6-relIn-src","p:sp6-relIn","p:sp6-door","to:src")
                , ("ep:sp6-relIn-tgt","p:sp6-relIn","p:sp6-inside","to:tgt")
                , ("ep:sp6-relOut-src","p:sp6-relOut","p:sp6-door","from:src")
                , ("ep:sp6-relOut-tgt","p:sp6-relOut","p:sp6-outside","from:tgt")
                , ("ep:sp6-triggBy","p:threat","p:sp6-lockedDoorCS","triggeredBy:SPES6-lockedDoor")
                ]
          , distinct   = [("p:sp6-inside","p:sp6-outside"),("p:sp6-relIn","p:sp6-relOut")]
          , folds      = []
          , conditions = []
          }
      , RuleSource
          { ruleName   = "spaces:FireEscape"
          , lhs        = Pattern
                [ ("p:sp6-door","spaces:Entrance")
                , ("p:sp6-emergExit","spaces:EmergencyExit")
                ]
                [ ("ep:sp6-emergExit","p:sp6-door","p:sp6-emergExit","hasProp:entrance-emergExit")
                ]
          , rhs        = Pattern
                [ ("p:sp6-door","spaces:Entrance")
                , ("p:sp6-emergExit","spaces:EmergencyExit")
                , ("p:sp6-fireEscapeCS","spaces:FireEscape")
                ]
                [ ("ep:sp6-emergExit","p:sp6-door","p:sp6-emergExit","hasProp:entrance-emergExit")
                , ("ep:sp6-feHasCtrl","p:sp6-fireEscapeCS","p:sp6-emergExit","hasControl:fireEscape-emergExit")
                ]
          , distinct   = []
          , folds      = []
          , conditions = [CondSource "Forbid" (Pattern
                    [ ("p:shared-cs-absent","spaces:FireEscape")
                    , ("p:sp6-door","spaces:Entrance")
                    , ("p:sp6-emergExit","spaces:EmergencyExit")
                    ]
                    [ ("ep:shared-hasControl-absent","p:shared-cs-absent","p:sp6-emergExit","hasControl:fireEscape-emergExit")
                    , ("ep:sp6-emergExit","p:sp6-door","p:sp6-emergExit","hasProp:entrance-emergExit")
                    ]), CondSource "Require" (Pattern
                    [ ("p:sp6-door","spaces:Entrance")
                    , ("p:sp6-doorPhysDanger","spaces:PhysicalDanger")
                    , ("p:sp6-emergExit","spaces:EmergencyExit")
                    , ("p:sp6-inside","spaces:PrivateSpace")
                    , ("p:sp6-insideFire","spaces:Fire")
                    , ("p:sp6-lockedDoorCS","spaces:LockedDoor")
                    , ("p:sp6-outside","spaces:Space")
                    , ("p:sp6-physLock","spaces:PhysicalLock")
                    , ("p:sp6-relIn","spaces:to")
                    , ("p:sp6-relOut","spaces:from")
                    , ("p:threat","spaces:E.D.SPES.6")
                    ]
                    [ ("ep:sp6-cbFire","p:threat","p:sp6-insideFire","causedBy:SPES6-fire")
                    , ("ep:sp6-door-physLock","p:sp6-door","p:sp6-physLock","hasProp:entrance-physLock")
                    , ("ep:sp6-doorPhysDanger","p:sp6-door","p:sp6-doorPhysDanger","hasProp:asset-physDanger")
                    , ("ep:sp6-emergExit","p:sp6-door","p:sp6-emergExit","hasProp:entrance-emergExit")
                    , ("ep:sp6-indPhysDanger","p:threat","p:sp6-doorPhysDanger","induces:SPES6-physDanger")
                    , ("ep:sp6-insideFire","p:sp6-inside","p:sp6-insideFire","hasProp:space-fire")
                    , ("ep:sp6-invDoor","p:threat","p:sp6-door","involves:SPES6-door")
                    , ("ep:sp6-invIn","p:threat","p:sp6-inside","involves:SPES6-inside")
                    , ("ep:sp6-invOut","p:threat","p:sp6-outside","involves:SPES6-outside")
                    , ("ep:sp6-lcks-hasCtrl","p:sp6-lockedDoorCS","p:sp6-physLock","hasControl:lockedDoor-physLock")
                    , ("ep:sp6-relIn-src","p:sp6-relIn","p:sp6-door","to:src")
                    , ("ep:sp6-relIn-tgt","p:sp6-relIn","p:sp6-inside","to:tgt")
                    , ("ep:sp6-relOut-src","p:sp6-relOut","p:sp6-door","from:src")
                    , ("ep:sp6-relOut-tgt","p:sp6-relOut","p:sp6-outside","from:tgt")
                    , ("ep:sp6-triggBy","p:threat","p:sp6-lockedDoorCS","triggeredBy:SPES6-lockedDoor")
                    ])]
          }
      , RuleSource
          { ruleName   = "rule #3"
          , lhs        = Pattern
                [ ("p:sp6-door","spaces:Entrance")
                , ("p:sp6-doorPhysDanger","spaces:PhysicalDanger")
                , ("p:sp6-emergExit","spaces:EmergencyExit")
                , ("p:sp6-fireEscapeCS","spaces:FireEscape")
                , ("p:sp6-inside","spaces:PrivateSpace")
                , ("p:sp6-insideFire","spaces:Fire")
                , ("p:sp6-lockedDoorCS","spaces:LockedDoor")
                , ("p:sp6-outside","spaces:Space")
                , ("p:sp6-physLock","spaces:PhysicalLock")
                , ("p:sp6-relIn","spaces:to")
                , ("p:sp6-relOut","spaces:from")
                , ("p:threat","spaces:E.D.SPES.6")
                ]
                [ ("ep:sp6-cbFire","p:threat","p:sp6-insideFire","causedBy:SPES6-fire")
                , ("ep:sp6-door-physLock","p:sp6-door","p:sp6-physLock","hasProp:entrance-physLock")
                , ("ep:sp6-doorPhysDanger","p:sp6-door","p:sp6-doorPhysDanger","hasProp:asset-physDanger")
                , ("ep:sp6-emergExit","p:sp6-door","p:sp6-emergExit","hasProp:entrance-emergExit")
                , ("ep:sp6-feHasCtrl","p:sp6-fireEscapeCS","p:sp6-emergExit","hasControl:fireEscape-emergExit")
                , ("ep:sp6-indPhysDanger","p:threat","p:sp6-doorPhysDanger","induces:SPES6-physDanger")
                , ("ep:sp6-insideFire","p:sp6-inside","p:sp6-insideFire","hasProp:space-fire")
                , ("ep:sp6-invDoor","p:threat","p:sp6-door","involves:SPES6-door")
                , ("ep:sp6-invIn","p:threat","p:sp6-inside","involves:SPES6-inside")
                , ("ep:sp6-invOut","p:threat","p:sp6-outside","involves:SPES6-outside")
                , ("ep:sp6-lcks-hasCtrl","p:sp6-lockedDoorCS","p:sp6-physLock","hasControl:lockedDoor-physLock")
                , ("ep:sp6-relIn-src","p:sp6-relIn","p:sp6-door","to:src")
                , ("ep:sp6-relIn-tgt","p:sp6-relIn","p:sp6-inside","to:tgt")
                , ("ep:sp6-relOut-src","p:sp6-relOut","p:sp6-door","from:src")
                , ("ep:sp6-relOut-tgt","p:sp6-relOut","p:sp6-outside","from:tgt")
                , ("ep:sp6-triggBy","p:threat","p:sp6-lockedDoorCS","triggeredBy:SPES6-lockedDoor")
                ]
          , rhs        = Pattern
                [ ("p:sp6-door","spaces:Entrance")
                , ("p:sp6-doorPhysDanger","spaces:PhysicalDanger")
                , ("p:sp6-emergExit","spaces:EmergencyExit")
                , ("p:sp6-fireEscapeCS","spaces:FireEscape")
                , ("p:sp6-inside","spaces:PrivateSpace")
                , ("p:sp6-insideFire","spaces:Fire")
                , ("p:sp6-lockedDoorCS","spaces:LockedDoor")
                , ("p:sp6-outside","spaces:Space")
                , ("p:sp6-physLock","spaces:PhysicalLock")
                , ("p:sp6-relIn","spaces:to")
                , ("p:sp6-relOut","spaces:from")
                , ("p:threat","spaces:E.D.SPES.6")
                ]
                [ ("ep:sp6-cbFire","p:threat","p:sp6-insideFire","causedBy:SPES6-fire")
                , ("ep:sp6-cbFireEscape","p:threat","p:sp6-fireEscapeCS","causedBy:SPES6-fireEscape")
                , ("ep:sp6-door-physLock","p:sp6-door","p:sp6-physLock","hasProp:entrance-physLock")
                , ("ep:sp6-doorPhysDanger","p:sp6-door","p:sp6-doorPhysDanger","hasProp:asset-physDanger")
                , ("ep:sp6-emergExit","p:sp6-door","p:sp6-emergExit","hasProp:entrance-emergExit")
                , ("ep:sp6-feHasCtrl","p:sp6-fireEscapeCS","p:sp6-emergExit","hasControl:fireEscape-emergExit")
                , ("ep:sp6-indPhysDanger","p:threat","p:sp6-doorPhysDanger","induces:SPES6-physDanger")
                , ("ep:sp6-insideFire","p:sp6-inside","p:sp6-insideFire","hasProp:space-fire")
                , ("ep:sp6-invDoor","p:threat","p:sp6-door","involves:SPES6-door")
                , ("ep:sp6-invIn","p:threat","p:sp6-inside","involves:SPES6-inside")
                , ("ep:sp6-invOut","p:threat","p:sp6-outside","involves:SPES6-outside")
                , ("ep:sp6-lcks-hasCtrl","p:sp6-lockedDoorCS","p:sp6-physLock","hasControl:lockedDoor-physLock")
                , ("ep:sp6-relIn-src","p:sp6-relIn","p:sp6-door","to:src")
                , ("ep:sp6-relIn-tgt","p:sp6-relIn","p:sp6-inside","to:tgt")
                , ("ep:sp6-relOut-src","p:sp6-relOut","p:sp6-door","from:src")
                , ("ep:sp6-relOut-tgt","p:sp6-relOut","p:sp6-outside","from:tgt")
                , ("ep:sp6-triggBy","p:threat","p:sp6-lockedDoorCS","triggeredBy:SPES6-lockedDoor")
                ]
          , distinct   = [("p:sp6-inside","p:sp6-outside"),("p:sp6-relIn","p:sp6-relOut")]
          , folds      = []
          , conditions = []
          }
      , RuleSource
          { ruleName   = "spaces:B.IS.BnUS.8"
          , lhs        = Pattern
                [ ("p:bis-boundary","spaces:Boundary")
                , ("p:bis-boundaryAccessible","spaces:Accessible")
                ]
                [ ("ep:bis-boundaryAccessible","p:bis-boundary","p:bis-boundaryAccessible","hasProp:asset-accessible")
                ]
          , rhs        = Pattern
                [ ("p:bis-boundary","spaces:Boundary")
                , ("p:bis-boundaryAccessible","spaces:Accessible")
                , ("p:threat","spaces:B.IS.BnUS.8")
                ]
                [ ("ep:bis-boundaryAccessible","p:bis-boundary","p:bis-boundaryAccessible","hasProp:asset-accessible")
                , ("ep:bis-induces","p:threat","p:bis-boundaryAccessible","induces:BnUS8-accessible")
                , ("ep:bis-invBound","p:threat","p:bis-boundary","involves:BnUS8-boundary")
                ]
          , distinct   = []
          , folds      = [FoldSource
                { foldLhs = Pattern
                    [ ("p:bis-boundary","spaces:Boundary")
                    , ("p:bis-boundaryAccessible","spaces:Accessible")
                    , ("p:bis-publicSpace","spaces:PublicSpace")
                    , ("p:bis-rel","spaces:with")
                    , ("p:threat","spaces:B.IS.BnUS.8")
                    ]
                    [ ("ep:bis-boundaryAccessible","p:bis-boundary","p:bis-boundaryAccessible","hasProp:asset-accessible")
                    , ("ep:bis-induces","p:threat","p:bis-boundaryAccessible","induces:BnUS8-accessible")
                    , ("ep:bis-invBound","p:threat","p:bis-boundary","involves:BnUS8-boundary")
                    , ("ep:bis-rel-src","p:bis-rel","p:bis-boundary","with:src")
                    , ("ep:bis-rel-tgt","p:bis-rel","p:bis-publicSpace","with:tgt")
                    ]
                , foldRhs = Pattern
                    [ ("p:bis-boundary","spaces:Boundary")
                    , ("p:bis-boundaryAccessible","spaces:Accessible")
                    , ("p:bis-publicSpace","spaces:PublicSpace")
                    , ("p:bis-rel","spaces:with")
                    , ("p:threat","spaces:B.IS.BnUS.8")
                    ]
                    [ ("ep:bis-boundaryAccessible","p:bis-boundary","p:bis-boundaryAccessible","hasProp:asset-accessible")
                    , ("ep:bis-induces","p:threat","p:bis-boundaryAccessible","induces:BnUS8-accessible")
                    , ("ep:bis-invBound","p:threat","p:bis-boundary","involves:BnUS8-boundary")
                    , ("ep:bis-invPubSpace","p:threat","p:bis-publicSpace","involves:BnUS8-public_space")
                    , ("ep:bis-rel-src","p:bis-rel","p:bis-boundary","with:src")
                    , ("ep:bis-rel-tgt","p:bis-rel","p:bis-publicSpace","with:tgt")
                    ]
                , foldDistinct = [] }]
          , conditions = [CondSource "Require" (Pattern
                    [ ("p:bis-boundary","spaces:Boundary")
                    , ("p:bis-boundaryAccessible","spaces:Accessible")
                    , ("p:bis-publicSpace","spaces:PublicSpace")
                    , ("p:bis-rel","spaces:with")
                    ]
                    [ ("ep:bis-boundaryAccessible","p:bis-boundary","p:bis-boundaryAccessible","hasProp:asset-accessible")
                    , ("ep:bis-rel-src","p:bis-rel","p:bis-boundary","with:src")
                    , ("ep:bis-rel-tgt","p:bis-rel","p:bis-publicSpace","with:tgt")
                    ])]
          }
      , RuleSource
          { ruleName   = "spaces:FireEscape #2"
          , lhs        = Pattern
                [ ("p:bis-boundary","spaces:Boundary")
                , ("p:bis-emergExit","spaces:EmergencyExit")
                ]
                [ ("ep:bis-emergExit","p:bis-boundary","p:bis-emergExit","hasProp:entrance-emergExit")
                ]
          , rhs        = Pattern
                [ ("p:bis-boundary","spaces:Boundary")
                , ("p:bis-emergExit","spaces:EmergencyExit")
                , ("p:bis-fireEscapeCS","spaces:FireEscape")
                ]
                [ ("ep:bis-emergExit","p:bis-boundary","p:bis-emergExit","hasProp:entrance-emergExit")
                , ("ep:bis-feHasCtrl","p:bis-fireEscapeCS","p:bis-emergExit","hasControl:fireEscape-emergExit")
                ]
          , distinct   = []
          , folds      = []
          , conditions = [CondSource "Forbid" (Pattern
                    [ ("p:bis-boundary","spaces:Boundary")
                    , ("p:bis-emergExit","spaces:EmergencyExit")
                    , ("p:shared-cs-absent","spaces:FireEscape")
                    ]
                    [ ("ep:bis-emergExit","p:bis-boundary","p:bis-emergExit","hasProp:entrance-emergExit")
                    , ("ep:shared-hasControl-absent","p:shared-cs-absent","p:bis-emergExit","hasControl:fireEscape-emergExit")
                    ]), CondSource "Require" (Pattern
                    [ ("p:bis-boundary","spaces:Boundary")
                    , ("p:bis-boundaryAccessible","spaces:Accessible")
                    , ("p:bis-emergExit","spaces:EmergencyExit")
                    , ("p:threat","spaces:B.IS.BnUS.8")
                    ]
                    [ ("ep:bis-boundaryAccessible","p:bis-boundary","p:bis-boundaryAccessible","hasProp:asset-accessible")
                    , ("ep:bis-emergExit","p:bis-boundary","p:bis-emergExit","hasProp:entrance-emergExit")
                    , ("ep:bis-induces","p:threat","p:bis-boundaryAccessible","induces:BnUS8-accessible")
                    , ("ep:bis-invBound","p:threat","p:bis-boundary","involves:BnUS8-boundary")
                    ])]
          }
      , RuleSource
          { ruleName   = "rule #4"
          , lhs        = Pattern
                [ ("p:bis-boundary","spaces:Boundary")
                , ("p:bis-boundaryAccessible","spaces:Accessible")
                , ("p:bis-emergExit","spaces:EmergencyExit")
                , ("p:bis-fireEscapeCS","spaces:FireEscape")
                , ("p:threat","spaces:B.IS.BnUS.8")
                ]
                [ ("ep:bis-boundaryAccessible","p:bis-boundary","p:bis-boundaryAccessible","hasProp:asset-accessible")
                , ("ep:bis-emergExit","p:bis-boundary","p:bis-emergExit","hasProp:entrance-emergExit")
                , ("ep:bis-feHasCtrl","p:bis-fireEscapeCS","p:bis-emergExit","hasControl:fireEscape-emergExit")
                , ("ep:bis-induces","p:threat","p:bis-boundaryAccessible","induces:BnUS8-accessible")
                , ("ep:bis-invBound","p:threat","p:bis-boundary","involves:BnUS8-boundary")
                ]
          , rhs        = Pattern
                [ ("p:bis-boundary","spaces:Boundary")
                , ("p:bis-boundaryAccessible","spaces:Accessible")
                , ("p:bis-emergExit","spaces:EmergencyExit")
                , ("p:bis-fireEscapeCS","spaces:FireEscape")
                , ("p:threat","spaces:B.IS.BnUS.8")
                ]
                [ ("ep:bis-boundaryAccessible","p:bis-boundary","p:bis-boundaryAccessible","hasProp:asset-accessible")
                , ("ep:bis-cbFireEscape","p:threat","p:bis-fireEscapeCS","causedBy:BnUS8-fireEscape")
                , ("ep:bis-emergExit","p:bis-boundary","p:bis-emergExit","hasProp:entrance-emergExit")
                , ("ep:bis-feHasCtrl","p:bis-fireEscapeCS","p:bis-emergExit","hasControl:fireEscape-emergExit")
                , ("ep:bis-induces","p:threat","p:bis-boundaryAccessible","induces:BnUS8-accessible")
                , ("ep:bis-invBound","p:threat","p:bis-boundary","involves:BnUS8-boundary")
                ]
          , distinct   = []
          , folds      = []
          , conditions = []
          }
      , RuleSource
          { ruleName   = "spaces:S.IS.BPSoB.8"
          , lhs        = Pattern
                [ ("p:siB-boundary","spaces:Boundary")
                , ("p:siB-boundaryAccessible","spaces:Accessible")
                , ("p:siB-privateSpace","spaces:PrivateSpace")
                , ("p:siB-rel","spaces:with")
                , ("p:siB-spaceAccessible","spaces:Accessible")
                , ("p:siB-spaceInaccessible","spaces:Inaccessible")
                ]
                [ ("ep:siB-bndAccessible","p:siB-boundary","p:siB-boundaryAccessible","hasProp:asset-accessible")
                , ("ep:siB-rel-src","p:siB-rel","p:siB-boundary","with:src")
                , ("ep:siB-rel-tgt","p:siB-rel","p:siB-privateSpace","with:tgt")
                , ("ep:siB-spcAccessible","p:siB-privateSpace","p:siB-spaceAccessible","hasProp:asset-accessible")
                , ("ep:siB-spcInaccessible","p:siB-privateSpace","p:siB-spaceInaccessible","hasProp:asset-inaccessible")
                ]
          , rhs        = Pattern
                [ ("p:siB-boundary","spaces:Boundary")
                , ("p:siB-boundaryAccessible","spaces:Accessible")
                , ("p:siB-privateSpace","spaces:PrivateSpace")
                , ("p:siB-rel","spaces:with")
                , ("p:siB-spaceAccessible","spaces:Accessible")
                , ("p:siB-spaceInaccessible","spaces:Inaccessible")
                , ("p:threat","spaces:S.IS.BPSoB.8")
                ]
                [ ("ep:siB-bndAccessible","p:siB-boundary","p:siB-boundaryAccessible","hasProp:asset-accessible")
                , ("ep:siB-cbInaccessible","p:threat","p:siB-spaceInaccessible","causedBy:BPSoB8-inaccessible")
                , ("ep:siB-induces","p:threat","p:siB-spaceAccessible","induces:BPSoB8-accessible")
                , ("ep:siB-invBound","p:threat","p:siB-boundary","involves:BPSoB8-door")
                , ("ep:siB-invSpace","p:threat","p:siB-privateSpace","involves:BPSoB8-private_space")
                , ("ep:siB-rel-src","p:siB-rel","p:siB-boundary","with:src")
                , ("ep:siB-rel-tgt","p:siB-rel","p:siB-privateSpace","with:tgt")
                , ("ep:siB-spcAccessible","p:siB-privateSpace","p:siB-spaceAccessible","hasProp:asset-accessible")
                , ("ep:siB-spcInaccessible","p:siB-privateSpace","p:siB-spaceInaccessible","hasProp:asset-inaccessible")
                ]
          , distinct   = [("p:siB-boundaryAccessible","p:siB-spaceAccessible")]
          , folds      = [FoldSource
                { foldLhs = Pattern
                    [ ("p:siB-boundary","spaces:Boundary")
                    , ("p:siB-boundaryAccessible","spaces:Accessible")
                    , ("p:siB-exit","spaces:Boundary")
                    , ("p:siB-exitAccessible","spaces:Accessible")
                    , ("p:siB-exitRel","spaces:with")
                    , ("p:siB-privateSpace","spaces:PrivateSpace")
                    , ("p:siB-rel","spaces:with")
                    , ("p:siB-spaceAccessible","spaces:Accessible")
                    , ("p:siB-spaceInaccessible","spaces:Inaccessible")
                    , ("p:threat","spaces:S.IS.BPSoB.8")
                    ]
                    [ ("ep:siB-bndAccessible","p:siB-boundary","p:siB-boundaryAccessible","hasProp:asset-accessible")
                    , ("ep:siB-cbInaccessible","p:threat","p:siB-spaceInaccessible","causedBy:BPSoB8-inaccessible")
                    , ("ep:siB-exitAccessible","p:siB-exit","p:siB-exitAccessible","hasProp:asset-accessible")
                    , ("ep:siB-exitRel-src","p:siB-exitRel","p:siB-exit","with:src")
                    , ("ep:siB-exitRel-tgt","p:siB-exitRel","p:siB-privateSpace","with:tgt")
                    , ("ep:siB-induces","p:threat","p:siB-spaceAccessible","induces:BPSoB8-accessible")
                    , ("ep:siB-invBound","p:threat","p:siB-boundary","involves:BPSoB8-door")
                    , ("ep:siB-invSpace","p:threat","p:siB-privateSpace","involves:BPSoB8-private_space")
                    , ("ep:siB-rel-src","p:siB-rel","p:siB-boundary","with:src")
                    , ("ep:siB-rel-tgt","p:siB-rel","p:siB-privateSpace","with:tgt")
                    , ("ep:siB-spcAccessible","p:siB-privateSpace","p:siB-spaceAccessible","hasProp:asset-accessible")
                    , ("ep:siB-spcInaccessible","p:siB-privateSpace","p:siB-spaceInaccessible","hasProp:asset-inaccessible")
                    ]
                , foldRhs = Pattern
                    [ ("p:siB-boundary","spaces:Boundary")
                    , ("p:siB-boundaryAccessible","spaces:Accessible")
                    , ("p:siB-exit","spaces:Boundary")
                    , ("p:siB-exitAccessible","spaces:Accessible")
                    , ("p:siB-exitRel","spaces:with")
                    , ("p:siB-privateSpace","spaces:PrivateSpace")
                    , ("p:siB-rel","spaces:with")
                    , ("p:siB-spaceAccessible","spaces:Accessible")
                    , ("p:siB-spaceInaccessible","spaces:Inaccessible")
                    , ("p:threat","spaces:S.IS.BPSoB.8")
                    ]
                    [ ("ep:siB-bndAccessible","p:siB-boundary","p:siB-boundaryAccessible","hasProp:asset-accessible")
                    , ("ep:siB-cbInaccessible","p:threat","p:siB-spaceInaccessible","causedBy:BPSoB8-inaccessible")
                    , ("ep:siB-exitAccessible","p:siB-exit","p:siB-exitAccessible","hasProp:asset-accessible")
                    , ("ep:siB-exitRel-src","p:siB-exitRel","p:siB-exit","with:src")
                    , ("ep:siB-exitRel-tgt","p:siB-exitRel","p:siB-privateSpace","with:tgt")
                    , ("ep:siB-indExit","p:threat","p:siB-exitAccessible","induces:BPSoB8-exitAccessible")
                    , ("ep:siB-induces","p:threat","p:siB-spaceAccessible","induces:BPSoB8-accessible")
                    , ("ep:siB-invBound","p:threat","p:siB-boundary","involves:BPSoB8-door")
                    , ("ep:siB-invExit","p:threat","p:siB-exit","involves:BPSoB8-exit")
                    , ("ep:siB-invSpace","p:threat","p:siB-privateSpace","involves:BPSoB8-private_space")
                    , ("ep:siB-rel-src","p:siB-rel","p:siB-boundary","with:src")
                    , ("ep:siB-rel-tgt","p:siB-rel","p:siB-privateSpace","with:tgt")
                    , ("ep:siB-spcAccessible","p:siB-privateSpace","p:siB-spaceAccessible","hasProp:asset-accessible")
                    , ("ep:siB-spcInaccessible","p:siB-privateSpace","p:siB-spaceInaccessible","hasProp:asset-inaccessible")
                    ]
                , foldDistinct = [("p:siB-boundary","p:siB-exit"),("p:siB-boundaryAccessible","p:siB-exitAccessible"),("p:siB-exitAccessible","p:siB-spaceAccessible")] }]
          , conditions = []
          }
      , RuleSource
          { ruleName   = "spaces:FireEscape #3"
          , lhs        = Pattern
                [ ("p:siB-boundary","spaces:Boundary")
                , ("p:siB-emergExit","spaces:EmergencyExit")
                ]
                [ ("ep:siB-emergExit","p:siB-boundary","p:siB-emergExit","hasProp:entrance-emergExit")
                ]
          , rhs        = Pattern
                [ ("p:siB-boundary","spaces:Boundary")
                , ("p:siB-emergExit","spaces:EmergencyExit")
                , ("p:siB-fireEscapeCS","spaces:FireEscape")
                ]
                [ ("ep:siB-emergExit","p:siB-boundary","p:siB-emergExit","hasProp:entrance-emergExit")
                , ("ep:siB-feHasCtrl","p:siB-fireEscapeCS","p:siB-emergExit","hasControl:fireEscape-emergExit")
                ]
          , distinct   = []
          , folds      = []
          , conditions = [CondSource "Forbid" (Pattern
                    [ ("p:shared-cs-absent","spaces:FireEscape")
                    , ("p:siB-boundary","spaces:Boundary")
                    , ("p:siB-emergExit","spaces:EmergencyExit")
                    ]
                    [ ("ep:shared-hasControl-absent","p:shared-cs-absent","p:siB-emergExit","hasControl:fireEscape-emergExit")
                    , ("ep:siB-emergExit","p:siB-boundary","p:siB-emergExit","hasProp:entrance-emergExit")
                    ]), CondSource "Require" (Pattern
                    [ ("p:siB-boundary","spaces:Boundary")
                    , ("p:siB-boundaryAccessible","spaces:Accessible")
                    , ("p:siB-emergExit","spaces:EmergencyExit")
                    , ("p:siB-privateSpace","spaces:PrivateSpace")
                    , ("p:siB-rel","spaces:with")
                    , ("p:siB-spaceAccessible","spaces:Accessible")
                    , ("p:siB-spaceInaccessible","spaces:Inaccessible")
                    , ("p:threat","spaces:S.IS.BPSoB.8")
                    ]
                    [ ("ep:siB-bndAccessible","p:siB-boundary","p:siB-boundaryAccessible","hasProp:asset-accessible")
                    , ("ep:siB-cbInaccessible","p:threat","p:siB-spaceInaccessible","causedBy:BPSoB8-inaccessible")
                    , ("ep:siB-emergExit","p:siB-boundary","p:siB-emergExit","hasProp:entrance-emergExit")
                    , ("ep:siB-induces","p:threat","p:siB-spaceAccessible","induces:BPSoB8-accessible")
                    , ("ep:siB-invBound","p:threat","p:siB-boundary","involves:BPSoB8-door")
                    , ("ep:siB-invSpace","p:threat","p:siB-privateSpace","involves:BPSoB8-private_space")
                    , ("ep:siB-rel-src","p:siB-rel","p:siB-boundary","with:src")
                    , ("ep:siB-rel-tgt","p:siB-rel","p:siB-privateSpace","with:tgt")
                    , ("ep:siB-spcAccessible","p:siB-privateSpace","p:siB-spaceAccessible","hasProp:asset-accessible")
                    , ("ep:siB-spcInaccessible","p:siB-privateSpace","p:siB-spaceInaccessible","hasProp:asset-inaccessible")
                    ])]
          }
      , RuleSource
          { ruleName   = "rule #5"
          , lhs        = Pattern
                [ ("p:siB-boundary","spaces:Boundary")
                , ("p:siB-boundaryAccessible","spaces:Accessible")
                , ("p:siB-emergExit","spaces:EmergencyExit")
                , ("p:siB-fireEscapeCS","spaces:FireEscape")
                , ("p:siB-privateSpace","spaces:PrivateSpace")
                , ("p:siB-rel","spaces:with")
                , ("p:siB-spaceAccessible","spaces:Accessible")
                , ("p:siB-spaceInaccessible","spaces:Inaccessible")
                , ("p:threat","spaces:S.IS.BPSoB.8")
                ]
                [ ("ep:siB-bndAccessible","p:siB-boundary","p:siB-boundaryAccessible","hasProp:asset-accessible")
                , ("ep:siB-cbInaccessible","p:threat","p:siB-spaceInaccessible","causedBy:BPSoB8-inaccessible")
                , ("ep:siB-emergExit","p:siB-boundary","p:siB-emergExit","hasProp:entrance-emergExit")
                , ("ep:siB-feHasCtrl","p:siB-fireEscapeCS","p:siB-emergExit","hasControl:fireEscape-emergExit")
                , ("ep:siB-induces","p:threat","p:siB-spaceAccessible","induces:BPSoB8-accessible")
                , ("ep:siB-invBound","p:threat","p:siB-boundary","involves:BPSoB8-door")
                , ("ep:siB-invSpace","p:threat","p:siB-privateSpace","involves:BPSoB8-private_space")
                , ("ep:siB-rel-src","p:siB-rel","p:siB-boundary","with:src")
                , ("ep:siB-rel-tgt","p:siB-rel","p:siB-privateSpace","with:tgt")
                , ("ep:siB-spcAccessible","p:siB-privateSpace","p:siB-spaceAccessible","hasProp:asset-accessible")
                , ("ep:siB-spcInaccessible","p:siB-privateSpace","p:siB-spaceInaccessible","hasProp:asset-inaccessible")
                ]
          , rhs        = Pattern
                [ ("p:siB-boundary","spaces:Boundary")
                , ("p:siB-boundaryAccessible","spaces:Accessible")
                , ("p:siB-emergExit","spaces:EmergencyExit")
                , ("p:siB-fireEscapeCS","spaces:FireEscape")
                , ("p:siB-privateSpace","spaces:PrivateSpace")
                , ("p:siB-rel","spaces:with")
                , ("p:siB-spaceAccessible","spaces:Accessible")
                , ("p:siB-spaceInaccessible","spaces:Inaccessible")
                , ("p:threat","spaces:S.IS.BPSoB.8")
                ]
                [ ("ep:siB-bndAccessible","p:siB-boundary","p:siB-boundaryAccessible","hasProp:asset-accessible")
                , ("ep:siB-cbFireEscape","p:threat","p:siB-fireEscapeCS","causedBy:BPSoB8-fireEscape")
                , ("ep:siB-cbInaccessible","p:threat","p:siB-spaceInaccessible","causedBy:BPSoB8-inaccessible")
                , ("ep:siB-emergExit","p:siB-boundary","p:siB-emergExit","hasProp:entrance-emergExit")
                , ("ep:siB-feHasCtrl","p:siB-fireEscapeCS","p:siB-emergExit","hasControl:fireEscape-emergExit")
                , ("ep:siB-induces","p:threat","p:siB-spaceAccessible","induces:BPSoB8-accessible")
                , ("ep:siB-invBound","p:threat","p:siB-boundary","involves:BPSoB8-door")
                , ("ep:siB-invSpace","p:threat","p:siB-privateSpace","involves:BPSoB8-private_space")
                , ("ep:siB-rel-src","p:siB-rel","p:siB-boundary","with:src")
                , ("ep:siB-rel-tgt","p:siB-rel","p:siB-privateSpace","with:tgt")
                , ("ep:siB-spcAccessible","p:siB-privateSpace","p:siB-spaceAccessible","hasProp:asset-accessible")
                , ("ep:siB-spcInaccessible","p:siB-privateSpace","p:siB-spaceInaccessible","hasProp:asset-inaccessible")
                ]
          , distinct   = [("p:siB-boundaryAccessible","p:siB-spaceAccessible")]
          , folds      = []
          , conditions = []
          }
      , RuleSource
          { ruleName   = "spaces:E.D.BnS.0"
          , lhs        = Pattern
                [ ("pb:bdDanger","spaces:PhysicalDanger")
                , ("pb:boundary","spaces:Boundary")
                ]
                [ ("epb:bd-danger","pb:boundary","pb:bdDanger","hasProp:asset-physDanger")
                ]
          , rhs        = Pattern
                [ ("pb:BnS0-threat","spaces:E.D.BnS.0")
                , ("pb:bdDanger","spaces:PhysicalDanger")
                , ("pb:boundary","spaces:Boundary")
                ]
                [ ("epb:bd-danger","pb:boundary","pb:bdDanger","hasProp:asset-physDanger")
                , ("epb:t-indDanger","pb:BnS0-threat","pb:bdDanger","induces:BnS0-physDanger")
                , ("epb:t-invBoundary","pb:BnS0-threat","pb:boundary","involves:BnS0-boundary")
                ]
          , distinct   = []
          , folds      = [FoldSource
                { foldLhs = Pattern
                    [ ("pb:BnS0-threat","spaces:E.D.BnS.0")
                    , ("pb:bdDanger","spaces:PhysicalDanger")
                    , ("pb:boundary","spaces:Boundary")
                    , ("pb:fire","spaces:Fire")
                    , ("pb:rel","spaces:with")
                    , ("pb:space","spaces:Space")
                    ]
                    [ ("epb:bd-danger","pb:boundary","pb:bdDanger","hasProp:asset-physDanger")
                    , ("epb:rel-src","pb:rel","pb:boundary","with:src")
                    , ("epb:rel-tgt","pb:rel","pb:space","with:tgt")
                    , ("epb:space-fire","pb:space","pb:fire","hasProp:space-fire")
                    , ("epb:t-indDanger","pb:BnS0-threat","pb:bdDanger","induces:BnS0-physDanger")
                    , ("epb:t-invBoundary","pb:BnS0-threat","pb:boundary","involves:BnS0-boundary")
                    ]
                , foldRhs = Pattern
                    [ ("pb:BnS0-threat","spaces:E.D.BnS.0")
                    , ("pb:bdDanger","spaces:PhysicalDanger")
                    , ("pb:boundary","spaces:Boundary")
                    , ("pb:fire","spaces:Fire")
                    , ("pb:rel","spaces:with")
                    , ("pb:space","spaces:Space")
                    ]
                    [ ("epb:bd-danger","pb:boundary","pb:bdDanger","hasProp:asset-physDanger")
                    , ("epb:rel-src","pb:rel","pb:boundary","with:src")
                    , ("epb:rel-tgt","pb:rel","pb:space","with:tgt")
                    , ("epb:space-fire","pb:space","pb:fire","hasProp:space-fire")
                    , ("epb:t-cbFire","pb:BnS0-threat","pb:fire","causedBy:BnS0-fire")
                    , ("epb:t-indDanger","pb:BnS0-threat","pb:bdDanger","induces:BnS0-physDanger")
                    , ("epb:t-invBoundary","pb:BnS0-threat","pb:boundary","involves:BnS0-boundary")
                    , ("epb:t-invSpace","pb:BnS0-threat","pb:space","involves:BnS0-adjacent_space")
                    ]
                , foldDistinct = [] }]
          , conditions = [CondSource "Require" (Pattern
                    [ ("pb:bdDanger","spaces:PhysicalDanger")
                    , ("pb:boundary","spaces:Boundary")
                    , ("pb:fire","spaces:Fire")
                    , ("pb:rel","spaces:with")
                    , ("pb:space","spaces:Space")
                    ]
                    [ ("epb:bd-danger","pb:boundary","pb:bdDanger","hasProp:asset-physDanger")
                    , ("epb:rel-src","pb:rel","pb:boundary","with:src")
                    , ("epb:rel-tgt","pb:rel","pb:space","with:tgt")
                    , ("epb:space-fire","pb:space","pb:fire","hasProp:space-fire")
                    ])]
          }
      , RuleSource
          { ruleName   = "spaces:S.D.nBPS.0"
          , lhs        = Pattern
                [ ("pd:fire","spaces:Fire")
                , ("pd:spDanger","spaces:PhysicalDanger")
                , ("pd:space","spaces:PrivateSpace")
                ]
                [ ("epd:space-danger","pd:space","pd:spDanger","hasProp:asset-physDanger")
                , ("epd:space-fire","pd:space","pd:fire","hasProp:space-fire")
                ]
          , rhs        = Pattern
                [ ("pd:fire","spaces:Fire")
                , ("pd:nBPS0-threat","spaces:S.D.nBPS.0")
                , ("pd:spDanger","spaces:PhysicalDanger")
                , ("pd:space","spaces:PrivateSpace")
                ]
                [ ("epd:space-danger","pd:space","pd:spDanger","hasProp:asset-physDanger")
                , ("epd:space-fire","pd:space","pd:fire","hasProp:space-fire")
                , ("epd:t-cbFire","pd:nBPS0-threat","pd:fire","causedBy:nBPS0-fire")
                , ("epd:t-indDanger","pd:nBPS0-threat","pd:spDanger","induces:nBPS0-physDanger")
                , ("epd:t-invSpace","pd:nBPS0-threat","pd:space","involves:nBPS0-space")
                ]
          , distinct   = []
          , folds      = [FoldSource
                { foldLhs = Pattern
                    [ ("pd:bdDanger","spaces:PhysicalDanger")
                    , ("pd:boundary","spaces:Boundary")
                    , ("pd:fire","spaces:Fire")
                    , ("pd:nBPS0-threat","spaces:S.D.nBPS.0")
                    , ("pd:rel","spaces:with")
                    , ("pd:spDanger","spaces:PhysicalDanger")
                    , ("pd:space","spaces:PrivateSpace")
                    ]
                    [ ("epd:bd-danger","pd:boundary","pd:bdDanger","hasProp:asset-physDanger")
                    , ("epd:rel-src","pd:rel","pd:boundary","with:src")
                    , ("epd:rel-tgt","pd:rel","pd:space","with:tgt")
                    , ("epd:space-danger","pd:space","pd:spDanger","hasProp:asset-physDanger")
                    , ("epd:space-fire","pd:space","pd:fire","hasProp:space-fire")
                    , ("epd:t-cbFire","pd:nBPS0-threat","pd:fire","causedBy:nBPS0-fire")
                    , ("epd:t-indDanger","pd:nBPS0-threat","pd:spDanger","induces:nBPS0-physDanger")
                    , ("epd:t-invSpace","pd:nBPS0-threat","pd:space","involves:nBPS0-space")
                    ]
                , foldRhs = Pattern
                    [ ("pd:bdDanger","spaces:PhysicalDanger")
                    , ("pd:boundary","spaces:Boundary")
                    , ("pd:fire","spaces:Fire")
                    , ("pd:nBPS0-threat","spaces:S.D.nBPS.0")
                    , ("pd:rel","spaces:with")
                    , ("pd:spDanger","spaces:PhysicalDanger")
                    , ("pd:space","spaces:PrivateSpace")
                    ]
                    [ ("epd:bd-danger","pd:boundary","pd:bdDanger","hasProp:asset-physDanger")
                    , ("epd:rel-src","pd:rel","pd:boundary","with:src")
                    , ("epd:rel-tgt","pd:rel","pd:space","with:tgt")
                    , ("epd:space-danger","pd:space","pd:spDanger","hasProp:asset-physDanger")
                    , ("epd:space-fire","pd:space","pd:fire","hasProp:space-fire")
                    , ("epd:t-cbBdDanger","pd:nBPS0-threat","pd:bdDanger","causedBy:nBPS0-physDanger")
                    , ("epd:t-cbFire","pd:nBPS0-threat","pd:fire","causedBy:nBPS0-fire")
                    , ("epd:t-indDanger","pd:nBPS0-threat","pd:spDanger","induces:nBPS0-physDanger")
                    , ("epd:t-invBoundary","pd:nBPS0-threat","pd:boundary","involves:nBPS0-boundary")
                    , ("epd:t-invSpace","pd:nBPS0-threat","pd:space","involves:nBPS0-space")
                    ]
                , foldDistinct = [("pd:bdDanger","pd:spDanger")] }]
          , conditions = [CondSource "Require" (Pattern
                    [ ("pd:bdDanger","spaces:PhysicalDanger")
                    , ("pd:boundary","spaces:Boundary")
                    , ("pd:fire","spaces:Fire")
                    , ("pd:rel","spaces:with")
                    , ("pd:spDanger","spaces:PhysicalDanger")
                    , ("pd:space","spaces:PrivateSpace")
                    ]
                    [ ("epd:bd-danger","pd:boundary","pd:bdDanger","hasProp:asset-physDanger")
                    , ("epd:rel-src","pd:rel","pd:boundary","with:src")
                    , ("epd:rel-tgt","pd:rel","pd:space","with:tgt")
                    , ("epd:space-danger","pd:space","pd:spDanger","hasProp:asset-physDanger")
                    , ("epd:space-fire","pd:space","pd:fire","hasProp:space-fire")
                    ])]
          }
      , RuleSource
          { ruleName   = "spaces:S.E.pBPS.9"
          , lhs        = Pattern
                [ ("pe:space","spaces:PrivateSpace")
                ]
                []
          , rhs        = Pattern
                [ ("pe:pBPS9-threat","spaces:S.E.pBPS.9")
                , ("pe:space","spaces:PrivateSpace")
                ]
                [ ("epe:t-invSpace","pe:pBPS9-threat","pe:space","involves:pBPS9-space")
                ]
          , distinct   = []
          , folds      = []
          , conditions = [CondSource "Forbid" (Pattern
                    [ ("pe:exit","spaces:Boundary")
                    , ("pe:rel","spaces:with")
                    , ("pe:space","spaces:PrivateSpace")
                    ]
                    [ ("epe:rel-src","pe:rel","pe:exit","with:src")
                    , ("epe:rel-tgt","pe:rel","pe:space","with:tgt")
                    ])]
          }
      , RuleSource
          { ruleName   = "spaces:B.C.SBS.8"
          , lhs        = Pattern
                [ ("pc:door","spaces:Boundary")
                , ("pc:doorAccessible","spaces:Accessible")
                , ("pc:doorCrimAccess","spaces:CriminalAccess")
                , ("pc:inside","spaces:Space")
                , ("pc:outside","spaces:Space")
                , ("pc:relIn","spaces:with")
                , ("pc:relOut","spaces:with")
                ]
                [ ("epc:doorAccessible","pc:door","pc:doorAccessible","hasProp:asset-accessible")
                , ("epc:doorCrimAccess","pc:door","pc:doorCrimAccess","hasProp:boundary-criminalAccess")
                , ("epc:relIn-src","pc:relIn","pc:door","with:src")
                , ("epc:relIn-tgt","pc:relIn","pc:inside","with:tgt")
                , ("epc:relOut-src","pc:relOut","pc:door","with:src")
                , ("epc:relOut-tgt","pc:relOut","pc:outside","with:tgt")
                ]
          , rhs        = Pattern
                [ ("pc:BCSBS8-threat","spaces:B.C.SBS.8")
                , ("pc:door","spaces:Boundary")
                , ("pc:doorAccessible","spaces:Accessible")
                , ("pc:doorCrimAccess","spaces:CriminalAccess")
                , ("pc:inside","spaces:Space")
                , ("pc:outside","spaces:Space")
                , ("pc:relIn","spaces:with")
                , ("pc:relOut","spaces:with")
                ]
                [ ("epc:doorAccessible","pc:door","pc:doorAccessible","hasProp:asset-accessible")
                , ("epc:doorCrimAccess","pc:door","pc:doorCrimAccess","hasProp:boundary-criminalAccess")
                , ("epc:relIn-src","pc:relIn","pc:door","with:src")
                , ("epc:relIn-tgt","pc:relIn","pc:inside","with:tgt")
                , ("epc:relOut-src","pc:relOut","pc:door","with:src")
                , ("epc:relOut-tgt","pc:relOut","pc:outside","with:tgt")
                , ("epc:t-cb","pc:BCSBS8-threat","pc:doorAccessible","causedBy:BCSBS8-accessible")
                , ("epc:t-ind","pc:BCSBS8-threat","pc:doorCrimAccess","induces:BCSBS8-criminalAccess")
                , ("epc:t-invDoor","pc:BCSBS8-threat","pc:door","involves:BCSBS8-door")
                , ("epc:t-invIn","pc:BCSBS8-threat","pc:inside","involves:BCSBS8-inside")
                , ("epc:t-invOut","pc:BCSBS8-threat","pc:outside","involves:BCSBS8-outside")
                ]
          , distinct   = [("pc:inside","pc:outside"),("pc:relIn","pc:relOut")]
          , folds      = []
          , conditions = []
          }
      , RuleSource
          { ruleName   = "spaces:PolicedOutside"
          , lhs        = Pattern
                [ ("pc:outPoliced","spaces:Policed")
                , ("pc:outside","spaces:Space")
                ]
                [ ("epc:outPoliced","pc:outside","pc:outPoliced","hasProp:space-policed")
                ]
          , rhs        = Pattern
                [ ("pc:outPoliced","spaces:Policed")
                , ("pc:outside","spaces:Space")
                , ("pc:policedOutCS","spaces:PolicedOutside")
                ]
                [ ("epc:outPoliced","pc:outside","pc:outPoliced","hasProp:space-policed")
                , ("epc:poHasCtrl","pc:policedOutCS","pc:outPoliced","hasControl:policedOutside-policed")
                ]
          , distinct   = []
          , folds      = []
          , conditions = [CondSource "Forbid" (Pattern
                    [ ("p:shared-cs-absent","spaces:PolicedOutside")
                    , ("pc:outPoliced","spaces:Policed")
                    , ("pc:outside","spaces:Space")
                    ]
                    [ ("ep:shared-hasControl-absent","p:shared-cs-absent","pc:outPoliced","hasControl:policedOutside-policed")
                    , ("epc:outPoliced","pc:outside","pc:outPoliced","hasProp:space-policed")
                    ]), CondSource "Require" (Pattern
                    [ ("pc:BCSBS8-threat","spaces:B.C.SBS.8")
                    , ("pc:door","spaces:Boundary")
                    , ("pc:doorAccessible","spaces:Accessible")
                    , ("pc:doorCrimAccess","spaces:CriminalAccess")
                    , ("pc:inside","spaces:Space")
                    , ("pc:outPoliced","spaces:Policed")
                    , ("pc:outside","spaces:Space")
                    , ("pc:relIn","spaces:with")
                    , ("pc:relOut","spaces:with")
                    ]
                    [ ("epc:doorAccessible","pc:door","pc:doorAccessible","hasProp:asset-accessible")
                    , ("epc:doorCrimAccess","pc:door","pc:doorCrimAccess","hasProp:boundary-criminalAccess")
                    , ("epc:outPoliced","pc:outside","pc:outPoliced","hasProp:space-policed")
                    , ("epc:relIn-src","pc:relIn","pc:door","with:src")
                    , ("epc:relIn-tgt","pc:relIn","pc:inside","with:tgt")
                    , ("epc:relOut-src","pc:relOut","pc:door","with:src")
                    , ("epc:relOut-tgt","pc:relOut","pc:outside","with:tgt")
                    , ("epc:t-cb","pc:BCSBS8-threat","pc:doorAccessible","causedBy:BCSBS8-accessible")
                    , ("epc:t-ind","pc:BCSBS8-threat","pc:doorCrimAccess","induces:BCSBS8-criminalAccess")
                    , ("epc:t-invDoor","pc:BCSBS8-threat","pc:door","involves:BCSBS8-door")
                    , ("epc:t-invIn","pc:BCSBS8-threat","pc:inside","involves:BCSBS8-inside")
                    , ("epc:t-invOut","pc:BCSBS8-threat","pc:outside","involves:BCSBS8-outside")
                    ])]
          }
      , RuleSource
          { ruleName   = "rule #6"
          , lhs        = Pattern
                [ ("pc:BCSBS8-threat","spaces:B.C.SBS.8")
                , ("pc:door","spaces:Boundary")
                , ("pc:doorAccessible","spaces:Accessible")
                , ("pc:doorCrimAccess","spaces:CriminalAccess")
                , ("pc:inside","spaces:Space")
                , ("pc:outPoliced","spaces:Policed")
                , ("pc:outside","spaces:Space")
                , ("pc:policedOutCS","spaces:PolicedOutside")
                , ("pc:relIn","spaces:with")
                , ("pc:relOut","spaces:with")
                ]
                [ ("epc:doorAccessible","pc:door","pc:doorAccessible","hasProp:asset-accessible")
                , ("epc:doorCrimAccess","pc:door","pc:doorCrimAccess","hasProp:boundary-criminalAccess")
                , ("epc:outPoliced","pc:outside","pc:outPoliced","hasProp:space-policed")
                , ("epc:poHasCtrl","pc:policedOutCS","pc:outPoliced","hasControl:policedOutside-policed")
                , ("epc:relIn-src","pc:relIn","pc:door","with:src")
                , ("epc:relIn-tgt","pc:relIn","pc:inside","with:tgt")
                , ("epc:relOut-src","pc:relOut","pc:door","with:src")
                , ("epc:relOut-tgt","pc:relOut","pc:outside","with:tgt")
                , ("epc:t-cb","pc:BCSBS8-threat","pc:doorAccessible","causedBy:BCSBS8-accessible")
                , ("epc:t-ind","pc:BCSBS8-threat","pc:doorCrimAccess","induces:BCSBS8-criminalAccess")
                , ("epc:t-invDoor","pc:BCSBS8-threat","pc:door","involves:BCSBS8-door")
                , ("epc:t-invIn","pc:BCSBS8-threat","pc:inside","involves:BCSBS8-inside")
                , ("epc:t-invOut","pc:BCSBS8-threat","pc:outside","involves:BCSBS8-outside")
                ]
          , rhs        = Pattern
                [ ("pc:BCSBS8-threat","spaces:B.C.SBS.8")
                , ("pc:door","spaces:Boundary")
                , ("pc:doorAccessible","spaces:Accessible")
                , ("pc:doorCrimAccess","spaces:CriminalAccess")
                , ("pc:inside","spaces:Space")
                , ("pc:outPoliced","spaces:Policed")
                , ("pc:outside","spaces:Space")
                , ("pc:policedOutCS","spaces:PolicedOutside")
                , ("pc:relIn","spaces:with")
                , ("pc:relOut","spaces:with")
                ]
                [ ("epc:doorAccessible","pc:door","pc:doorAccessible","hasProp:asset-accessible")
                , ("epc:doorCrimAccess","pc:door","pc:doorCrimAccess","hasProp:boundary-criminalAccess")
                , ("epc:outPoliced","pc:outside","pc:outPoliced","hasProp:space-policed")
                , ("epc:poHasCtrl","pc:policedOutCS","pc:outPoliced","hasControl:policedOutside-policed")
                , ("epc:relIn-src","pc:relIn","pc:door","with:src")
                , ("epc:relIn-tgt","pc:relIn","pc:inside","with:tgt")
                , ("epc:relOut-src","pc:relOut","pc:door","with:src")
                , ("epc:relOut-tgt","pc:relOut","pc:outside","with:tgt")
                , ("epc:t-cb","pc:BCSBS8-threat","pc:doorAccessible","causedBy:BCSBS8-accessible")
                , ("epc:t-cbPo","pc:BCSBS8-threat","pc:policedOutCS","causedBy:BCSBS8-policedOutside")
                , ("epc:t-ind","pc:BCSBS8-threat","pc:doorCrimAccess","induces:BCSBS8-criminalAccess")
                , ("epc:t-invDoor","pc:BCSBS8-threat","pc:door","involves:BCSBS8-door")
                , ("epc:t-invIn","pc:BCSBS8-threat","pc:inside","involves:BCSBS8-inside")
                , ("epc:t-invOut","pc:BCSBS8-threat","pc:outside","involves:BCSBS8-outside")
                ]
          , distinct   = []
          , folds      = []
          , conditions = []
          }
      , RuleSource
          { ruleName   = "spaces:PolicedInside"
          , lhs        = Pattern
                [ ("pc:inPoliced","spaces:Policed")
                , ("pc:inside","spaces:Space")
                ]
                [ ("epc:inPoliced","pc:inside","pc:inPoliced","hasProp:space-policed")
                ]
          , rhs        = Pattern
                [ ("pc:inPoliced","spaces:Policed")
                , ("pc:inside","spaces:Space")
                , ("pc:policedInCS","spaces:PolicedInside")
                ]
                [ ("epc:inPoliced","pc:inside","pc:inPoliced","hasProp:space-policed")
                , ("epc:piHasCtrl","pc:policedInCS","pc:inPoliced","hasControl:policedInside-policed")
                ]
          , distinct   = []
          , folds      = []
          , conditions = [CondSource "Forbid" (Pattern
                    [ ("p:shared-cs-absent","spaces:PolicedInside")
                    , ("pc:inPoliced","spaces:Policed")
                    , ("pc:inside","spaces:Space")
                    ]
                    [ ("ep:shared-hasControl-absent","p:shared-cs-absent","pc:inPoliced","hasControl:policedInside-policed")
                    , ("epc:inPoliced","pc:inside","pc:inPoliced","hasProp:space-policed")
                    ]), CondSource "Require" (Pattern
                    [ ("pc:BCSBS8-threat","spaces:B.C.SBS.8")
                    , ("pc:door","spaces:Boundary")
                    , ("pc:doorAccessible","spaces:Accessible")
                    , ("pc:doorCrimAccess","spaces:CriminalAccess")
                    , ("pc:inPoliced","spaces:Policed")
                    , ("pc:inside","spaces:Space")
                    , ("pc:outside","spaces:Space")
                    , ("pc:relIn","spaces:with")
                    , ("pc:relOut","spaces:with")
                    ]
                    [ ("epc:doorAccessible","pc:door","pc:doorAccessible","hasProp:asset-accessible")
                    , ("epc:doorCrimAccess","pc:door","pc:doorCrimAccess","hasProp:boundary-criminalAccess")
                    , ("epc:inPoliced","pc:inside","pc:inPoliced","hasProp:space-policed")
                    , ("epc:relIn-src","pc:relIn","pc:door","with:src")
                    , ("epc:relIn-tgt","pc:relIn","pc:inside","with:tgt")
                    , ("epc:relOut-src","pc:relOut","pc:door","with:src")
                    , ("epc:relOut-tgt","pc:relOut","pc:outside","with:tgt")
                    , ("epc:t-cb","pc:BCSBS8-threat","pc:doorAccessible","causedBy:BCSBS8-accessible")
                    , ("epc:t-ind","pc:BCSBS8-threat","pc:doorCrimAccess","induces:BCSBS8-criminalAccess")
                    , ("epc:t-invDoor","pc:BCSBS8-threat","pc:door","involves:BCSBS8-door")
                    , ("epc:t-invIn","pc:BCSBS8-threat","pc:inside","involves:BCSBS8-inside")
                    , ("epc:t-invOut","pc:BCSBS8-threat","pc:outside","involves:BCSBS8-outside")
                    ])]
          }
      , RuleSource
          { ruleName   = "rule #7"
          , lhs        = Pattern
                [ ("pc:BCSBS8-threat","spaces:B.C.SBS.8")
                , ("pc:door","spaces:Boundary")
                , ("pc:doorAccessible","spaces:Accessible")
                , ("pc:doorCrimAccess","spaces:CriminalAccess")
                , ("pc:inPoliced","spaces:Policed")
                , ("pc:inside","spaces:Space")
                , ("pc:outside","spaces:Space")
                , ("pc:policedInCS","spaces:PolicedInside")
                , ("pc:relIn","spaces:with")
                , ("pc:relOut","spaces:with")
                ]
                [ ("epc:doorAccessible","pc:door","pc:doorAccessible","hasProp:asset-accessible")
                , ("epc:doorCrimAccess","pc:door","pc:doorCrimAccess","hasProp:boundary-criminalAccess")
                , ("epc:inPoliced","pc:inside","pc:inPoliced","hasProp:space-policed")
                , ("epc:piHasCtrl","pc:policedInCS","pc:inPoliced","hasControl:policedInside-policed")
                , ("epc:relIn-src","pc:relIn","pc:door","with:src")
                , ("epc:relIn-tgt","pc:relIn","pc:inside","with:tgt")
                , ("epc:relOut-src","pc:relOut","pc:door","with:src")
                , ("epc:relOut-tgt","pc:relOut","pc:outside","with:tgt")
                , ("epc:t-cb","pc:BCSBS8-threat","pc:doorAccessible","causedBy:BCSBS8-accessible")
                , ("epc:t-ind","pc:BCSBS8-threat","pc:doorCrimAccess","induces:BCSBS8-criminalAccess")
                , ("epc:t-invDoor","pc:BCSBS8-threat","pc:door","involves:BCSBS8-door")
                , ("epc:t-invIn","pc:BCSBS8-threat","pc:inside","involves:BCSBS8-inside")
                , ("epc:t-invOut","pc:BCSBS8-threat","pc:outside","involves:BCSBS8-outside")
                ]
          , rhs        = Pattern
                [ ("pc:BCSBS8-threat","spaces:B.C.SBS.8")
                , ("pc:door","spaces:Boundary")
                , ("pc:doorAccessible","spaces:Accessible")
                , ("pc:doorCrimAccess","spaces:CriminalAccess")
                , ("pc:inPoliced","spaces:Policed")
                , ("pc:inside","spaces:Space")
                , ("pc:outside","spaces:Space")
                , ("pc:policedInCS","spaces:PolicedInside")
                , ("pc:relIn","spaces:with")
                , ("pc:relOut","spaces:with")
                ]
                [ ("epc:doorAccessible","pc:door","pc:doorAccessible","hasProp:asset-accessible")
                , ("epc:doorCrimAccess","pc:door","pc:doorCrimAccess","hasProp:boundary-criminalAccess")
                , ("epc:inPoliced","pc:inside","pc:inPoliced","hasProp:space-policed")
                , ("epc:piHasCtrl","pc:policedInCS","pc:inPoliced","hasControl:policedInside-policed")
                , ("epc:relIn-src","pc:relIn","pc:door","with:src")
                , ("epc:relIn-tgt","pc:relIn","pc:inside","with:tgt")
                , ("epc:relOut-src","pc:relOut","pc:door","with:src")
                , ("epc:relOut-tgt","pc:relOut","pc:outside","with:tgt")
                , ("epc:t-cb","pc:BCSBS8-threat","pc:doorAccessible","causedBy:BCSBS8-accessible")
                , ("epc:t-cbPi","pc:BCSBS8-threat","pc:policedInCS","causedBy:BCSBS8-policedInside")
                , ("epc:t-ind","pc:BCSBS8-threat","pc:doorCrimAccess","induces:BCSBS8-criminalAccess")
                , ("epc:t-invDoor","pc:BCSBS8-threat","pc:door","involves:BCSBS8-door")
                , ("epc:t-invIn","pc:BCSBS8-threat","pc:inside","involves:BCSBS8-inside")
                , ("epc:t-invOut","pc:BCSBS8-threat","pc:outside","involves:BCSBS8-outside")
                ]
          , distinct   = []
          , folds      = []
          , conditions = []
          }
      , RuleSource
          { ruleName   = "spaces:S.C.SBSmE.3"
          , lhs        = Pattern
                [ ("pm:door","spaces:Boundary")
                , ("pm:doorAccessible","spaces:Accessible")
                , ("pm:inCriminality","spaces:Criminality")
                , ("pm:inside","spaces:Space")
                , ("pm:outCriminality","spaces:Criminality")
                , ("pm:outside","spaces:Space")
                , ("pm:relIn","spaces:with")
                , ("pm:relOut","spaces:with")
                ]
                [ ("epm:doorAccessible","pm:door","pm:doorAccessible","hasProp:asset-accessible")
                , ("epm:inCriminality","pm:inside","pm:inCriminality","hasProp:space-criminality")
                , ("epm:outCriminality","pm:outside","pm:outCriminality","hasProp:space-criminality")
                , ("epm:relIn-src","pm:relIn","pm:door","with:src")
                , ("epm:relIn-tgt","pm:relIn","pm:inside","with:tgt")
                , ("epm:relOut-src","pm:relOut","pm:door","with:src")
                , ("epm:relOut-tgt","pm:relOut","pm:outside","with:tgt")
                ]
          , rhs        = Pattern
                [ ("pm:SBSmE3-threat","spaces:S.C.SBSmE.3")
                , ("pm:door","spaces:Boundary")
                , ("pm:doorAccessible","spaces:Accessible")
                , ("pm:inCriminality","spaces:Criminality")
                , ("pm:inside","spaces:Space")
                , ("pm:outCriminality","spaces:Criminality")
                , ("pm:outside","spaces:Space")
                , ("pm:relIn","spaces:with")
                , ("pm:relOut","spaces:with")
                ]
                [ ("epm:doorAccessible","pm:door","pm:doorAccessible","hasProp:asset-accessible")
                , ("epm:inCriminality","pm:inside","pm:inCriminality","hasProp:space-criminality")
                , ("epm:outCriminality","pm:outside","pm:outCriminality","hasProp:space-criminality")
                , ("epm:relIn-src","pm:relIn","pm:door","with:src")
                , ("epm:relIn-tgt","pm:relIn","pm:inside","with:tgt")
                , ("epm:relOut-src","pm:relOut","pm:door","with:src")
                , ("epm:relOut-tgt","pm:relOut","pm:outside","with:tgt")
                , ("epm:t-cbAccessible","pm:SBSmE3-threat","pm:doorAccessible","causedBy:SBSmE3-accessible")
                , ("epm:t-cbCriminality","pm:SBSmE3-threat","pm:outCriminality","causedBy:SBSmE3-criminality")
                , ("epm:t-ind","pm:SBSmE3-threat","pm:inCriminality","induces:SBSmE3-criminality")
                , ("epm:t-invDoor","pm:SBSmE3-threat","pm:door","involves:SBSmE3-door")
                , ("epm:t-invIn","pm:SBSmE3-threat","pm:inside","involves:SBSmE3-inside")
                , ("epm:t-invOut","pm:SBSmE3-threat","pm:outside","involves:SBSmE3-outside")
                ]
          , distinct   = [("pm:inside","pm:outside"),("pm:relIn","pm:relOut")]
          , folds      = [FoldSource
                { foldLhs = Pattern
                    [ ("pm:SBSmE3-threat","spaces:S.C.SBSmE.3")
                    , ("pm:door","spaces:Boundary")
                    , ("pm:doorAccessible","spaces:Accessible")
                    , ("pm:exit","spaces:Entrance")
                    , ("pm:exitCrimAccess","spaces:CriminalAccess")
                    , ("pm:inCriminality","spaces:Criminality")
                    , ("pm:inside","spaces:Space")
                    , ("pm:outCriminality","spaces:Criminality")
                    , ("pm:outside","spaces:Space")
                    , ("pm:relExit","spaces:with")
                    , ("pm:relIn","spaces:with")
                    , ("pm:relOut","spaces:with")
                    ]
                    [ ("epm:doorAccessible","pm:door","pm:doorAccessible","hasProp:asset-accessible")
                    , ("epm:exitCrimAccess","pm:exit","pm:exitCrimAccess","hasProp:boundary-criminalAccess")
                    , ("epm:inCriminality","pm:inside","pm:inCriminality","hasProp:space-criminality")
                    , ("epm:outCriminality","pm:outside","pm:outCriminality","hasProp:space-criminality")
                    , ("epm:relExit-src","pm:relExit","pm:exit","with:src")
                    , ("epm:relExit-tgt","pm:relExit","pm:inside","with:tgt")
                    , ("epm:relIn-src","pm:relIn","pm:door","with:src")
                    , ("epm:relIn-tgt","pm:relIn","pm:inside","with:tgt")
                    , ("epm:relOut-src","pm:relOut","pm:door","with:src")
                    , ("epm:relOut-tgt","pm:relOut","pm:outside","with:tgt")
                    , ("epm:t-cbAccessible","pm:SBSmE3-threat","pm:doorAccessible","causedBy:SBSmE3-accessible")
                    , ("epm:t-cbCriminality","pm:SBSmE3-threat","pm:outCriminality","causedBy:SBSmE3-criminality")
                    , ("epm:t-ind","pm:SBSmE3-threat","pm:inCriminality","induces:SBSmE3-criminality")
                    , ("epm:t-invDoor","pm:SBSmE3-threat","pm:door","involves:SBSmE3-door")
                    , ("epm:t-invIn","pm:SBSmE3-threat","pm:inside","involves:SBSmE3-inside")
                    , ("epm:t-invOut","pm:SBSmE3-threat","pm:outside","involves:SBSmE3-outside")
                    ]
                , foldRhs = Pattern
                    [ ("pm:SBSmE3-threat","spaces:S.C.SBSmE.3")
                    , ("pm:door","spaces:Boundary")
                    , ("pm:doorAccessible","spaces:Accessible")
                    , ("pm:exit","spaces:Entrance")
                    , ("pm:exitCrimAccess","spaces:CriminalAccess")
                    , ("pm:inCriminality","spaces:Criminality")
                    , ("pm:inside","spaces:Space")
                    , ("pm:outCriminality","spaces:Criminality")
                    , ("pm:outside","spaces:Space")
                    , ("pm:relExit","spaces:with")
                    , ("pm:relIn","spaces:with")
                    , ("pm:relOut","spaces:with")
                    ]
                    [ ("epm:doorAccessible","pm:door","pm:doorAccessible","hasProp:asset-accessible")
                    , ("epm:exitCrimAccess","pm:exit","pm:exitCrimAccess","hasProp:boundary-criminalAccess")
                    , ("epm:inCriminality","pm:inside","pm:inCriminality","hasProp:space-criminality")
                    , ("epm:outCriminality","pm:outside","pm:outCriminality","hasProp:space-criminality")
                    , ("epm:relExit-src","pm:relExit","pm:exit","with:src")
                    , ("epm:relExit-tgt","pm:relExit","pm:inside","with:tgt")
                    , ("epm:relIn-src","pm:relIn","pm:door","with:src")
                    , ("epm:relIn-tgt","pm:relIn","pm:inside","with:tgt")
                    , ("epm:relOut-src","pm:relOut","pm:door","with:src")
                    , ("epm:relOut-tgt","pm:relOut","pm:outside","with:tgt")
                    , ("epm:t-cbAccessible","pm:SBSmE3-threat","pm:doorAccessible","causedBy:SBSmE3-accessible")
                    , ("epm:t-cbCriminality","pm:SBSmE3-threat","pm:outCriminality","causedBy:SBSmE3-criminality")
                    , ("epm:t-cbExit","pm:SBSmE3-threat","pm:exitCrimAccess","causedBy:SBSmE3-criminalAccess")
                    , ("epm:t-ind","pm:SBSmE3-threat","pm:inCriminality","induces:SBSmE3-criminality")
                    , ("epm:t-invDoor","pm:SBSmE3-threat","pm:door","involves:SBSmE3-door")
                    , ("epm:t-invExit","pm:SBSmE3-threat","pm:exit","involves:SBSmE3-exit")
                    , ("epm:t-invIn","pm:SBSmE3-threat","pm:inside","involves:SBSmE3-inside")
                    , ("epm:t-invOut","pm:SBSmE3-threat","pm:outside","involves:SBSmE3-outside")
                    ]
                , foldDistinct = [("pm:inCriminality","pm:outCriminality")] }]
          , conditions = [CondSource "Require" (Pattern
                    [ ("pm:door","spaces:Boundary")
                    , ("pm:doorAccessible","spaces:Accessible")
                    , ("pm:exit","spaces:Entrance")
                    , ("pm:exitCrimAccess","spaces:CriminalAccess")
                    , ("pm:inCriminality","spaces:Criminality")
                    , ("pm:inside","spaces:Space")
                    , ("pm:outCriminality","spaces:Criminality")
                    , ("pm:outside","spaces:Space")
                    , ("pm:relExit","spaces:with")
                    , ("pm:relIn","spaces:with")
                    , ("pm:relOut","spaces:with")
                    ]
                    [ ("epm:doorAccessible","pm:door","pm:doorAccessible","hasProp:asset-accessible")
                    , ("epm:exitCrimAccess","pm:exit","pm:exitCrimAccess","hasProp:boundary-criminalAccess")
                    , ("epm:inCriminality","pm:inside","pm:inCriminality","hasProp:space-criminality")
                    , ("epm:outCriminality","pm:outside","pm:outCriminality","hasProp:space-criminality")
                    , ("epm:relExit-src","pm:relExit","pm:exit","with:src")
                    , ("epm:relExit-tgt","pm:relExit","pm:inside","with:tgt")
                    , ("epm:relIn-src","pm:relIn","pm:door","with:src")
                    , ("epm:relIn-tgt","pm:relIn","pm:inside","with:tgt")
                    , ("epm:relOut-src","pm:relOut","pm:door","with:src")
                    , ("epm:relOut-tgt","pm:relOut","pm:outside","with:tgt")
                    ])]
          }
      ]
  }
